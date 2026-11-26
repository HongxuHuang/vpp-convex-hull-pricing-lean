import Paper3lean.Potential
import Paper3lean.ZeroGap

/-!
# Separable convex-cost integer flows: optimality gives node potentials

An integer flow that is optimal among feasible integer flows has no negative closed walk in its
residual graph (otherwise augmenting one unit along a vertex-simple negative cycle lowers the
cost). By `Walks.potential_exists` there are node potentials `p` with reduced-cost optimality on
every residual arc, and then for any flow `y` within bounds
`cost y - cost x ≥ ∑ₑ (y e - x e) (p (tgt e) - p (src e))`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset Walks

structure Net (V E : Type*) where
  src : E → V
  tgt : E → V
  lo : E → ℤ
  hi : E → ℤ
  φ : E → ℤ → ℝ
  conv : ∀ e, DConvex (φ e)

namespace Net

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Net V E)

def netOut (x : E → ℤ) (v : V) : ℤ :=
  ∑ e, x e * ((if N.src e = v then 1 else 0) - (if N.tgt e = v then 1 else 0))

def Bounded (x : E → ℤ) : Prop := ∀ e, N.lo e ≤ x e ∧ x e ≤ N.hi e

def Feasible (b : V → ℤ) (x : E → ℤ) : Prop := N.Bounded x ∧ ∀ v, N.netOut x v = b v

def cost (x : E → ℤ) : ℝ := ∑ e, N.φ e (x e)

/-! ### residual arcs `(e, true)` forward, `(e, false)` backward -/

def avail (x : E → ℤ) (a : E × Bool) : Prop :=
  if a.2 then x a.1 < N.hi a.1 else N.lo a.1 < x a.1

def rfrom (a : E × Bool) : V := if a.2 then N.src a.1 else N.tgt a.1
def rto (a : E × Bool) : V := if a.2 then N.tgt a.1 else N.src a.1

def marg (x : E → ℤ) (a : E × Bool) : ℝ :=
  if a.2 then N.φ a.1 (x a.1 + 1) - N.φ a.1 (x a.1) else N.φ a.1 (x a.1 - 1) - N.φ a.1 (x a.1)

def chi (a : E × Bool) : E → ℤ := fun e => if e = a.1 then (if a.2 then 1 else -1) else 0

def radj (x : E → ℤ) (u v : V) : Prop := ∃ a, N.avail x a ∧ N.rfrom a = u ∧ N.rto a = v

open Classical in
def rset (x : E → ℤ) (u v : V) : Finset (E × Bool) :=
  univ.filter (fun a => N.avail x a ∧ N.rfrom a = u ∧ N.rto a = v)

def rwt (x : E → ℤ) (u v : V) : ℝ :=
  if h : (N.rset x u v).Nonempty then (N.rset x u v).inf' h (N.marg x) else 0

lemma rwt_le (x : E → ℤ) (a : E × Bool) (ha : N.avail x a) :
    N.rwt x (N.rfrom a) (N.rto a) ≤ N.marg x a := by
  have hmem : a ∈ N.rset x (N.rfrom a) (N.rto a) := by simp [rset, ha]
  unfold rwt; rw [dif_pos ⟨a, hmem⟩]
  exact Finset.inf'_le _ hmem

lemma exists_sel (x : E → ℤ) {u v : V} (h : N.radj x u v) :
    ∃ a, N.avail x a ∧ N.rfrom a = u ∧ N.rto a = v ∧ N.marg x a = N.rwt x u v := by
  obtain ⟨a, ha⟩ := h
  have hne : (N.rset x u v).Nonempty := ⟨a, by simp [rset, ha]⟩
  obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_inf' hne (N.marg x)
  simp only [rset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  refine ⟨b, hb.1, hb.2.1, hb.2.2, ?_⟩
  unfold rwt; rw [dif_pos hne, hbeq]

/-! ### linear algebra of `netOut` -/

lemma netOut_add (x y : E → ℤ) (v : V) : N.netOut (x + y) v = N.netOut x v + N.netOut y v := by
  unfold netOut; rw [← Finset.sum_add_distrib]; congr 1; ext e; simp [add_mul]

lemma netOut_zero (v : V) : N.netOut 0 v = 0 := by simp [netOut]

lemma netOut_list_sum (l : List (E → ℤ)) (v : V) :
    N.netOut l.sum v = (l.map (fun f => N.netOut f v)).sum := by
  induction l with
  | nil => simp [netOut_zero]
  | cons f l ih => simp [netOut_add, ih]

lemma netOut_chi (a : E × Bool) (v : V) :
    N.netOut (chi a) v = (if N.rfrom a = v then 1 else 0) - (if N.rto a = v then 1 else 0) := by
  unfold netOut chi
  rw [Finset.sum_eq_single a.1 (fun e _ he => by simp [he]) (by simp)]
  obtain ⟨e, b⟩ := a
  cases b <;> simp [rfrom, rto]

lemma list_sum_ite_eq {α : Type*} [DecidableEq α] (l : List α) (v : α) :
    (l.map (fun b => if b = v then (1 : ℤ) else 0)).sum = l.count v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    split_ifs <;> simp; omega

lemma list_sum_ite_mem {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (v : α) :
    (l.map (fun b => if b = v then (1 : ℤ) else 0)).sum = if v ∈ l then 1 else 0 := by
  rw [list_sum_ite_eq]
  split_ifs with h
  · exact_mod_cast List.count_eq_one_of_mem hl h
  · simp [List.count_eq_zero_of_not_mem h]

lemma lsum_sub {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

lemma list_sum_apply {α : Type*} (l : List (α → ℤ)) (a : α) :
    l.sum a = (l.map (fun f => f a)).sum := by
  induction l with
  | nil => simp
  | cons f t ih => simp [ih]

/-! ### per-arc convexity facts -/

lemma arc_lb {h : ℤ → ℝ} (hc : DConvex h) (x y : ℤ) :
    (y > x → h y - h x ≥ (h (x + 1) - h x) * (y - x)) ∧
    (y < x → h y - h x ≥ (h (x - 1) - h x) * (x - y)) := by
  constructor
  · intro _; have := support_line hc x y; linarith
  · intro _
    have := support_line hc (x - 1) y
    rw [sub_add_cancel] at this
    push_cast at this
    nlinarith [this]

lemma arc_two {h : ℤ → ℝ} (hc : DConvex h) (x : ℤ) : 0 ≤ (h (x + 1) - h x) + (h (x - 1) - h x) := by
  have := hc (x - 1)
  rw [show x - 1 + 1 = x by ring, show x - 1 + 2 = x + 1 by ring] at this
  linarith

/-- the augmentation step: a vertex-simple negative cycle contradicts optimality -/
theorem no_neg_cycle (b : V → ℤ) (x : E → ℤ) (hx : N.Feasible b x)
    (hopt : ∀ y, N.Feasible b y → N.cost x ≤ N.cost y) :
    NoNegCycle (N.radj x) (N.rwt x) := by
  intro x0 l0 hv0
  by_contra hneg0
  push_neg at hneg0
  obtain ⟨z, l, hnd, hv, hw⟩ := neg_cycle_nodup (adj := N.radj x) (w := N.rwt x) l0.length x0 l0
    le_rfl hv0 hneg0
  set ps := pairs (z :: (l ++ [z])) with hps
  have hne : Nonempty (E × Bool) := by
    have hmem : (z, (l ++ [z]).head (by simp)) ∈ ps := by cases l <;> simp [hps]
    obtain ⟨a, _⟩ := hv _ hmem
    exact ⟨a⟩
  -- choose a minimizing residual arc for every step of the cycle
  have hsel : ∀ p : V × V, ∃ a, N.radj x p.1 p.2 →
      N.avail x a ∧ N.rfrom a = p.1 ∧ N.rto a = p.2 ∧ N.marg x a = N.rwt x p.1 p.2 := by
    intro p
    by_cases h : N.radj x p.1 p.2
    · obtain ⟨a, ha⟩ := N.exists_sel x h; exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary (E × Bool), fun h' => absurd h' h⟩
  choose sel hsel using hsel
  have hsp : ∀ p ∈ ps, N.avail x (sel p) ∧ N.rfrom (sel p) = p.1 ∧ N.rto (sel p) = p.2 ∧
      N.marg x (sel p) = N.rwt x p.1 p.2 := fun p hp => hsel p (hv p hp)
  obtain ⟨arcs, harcs⟩ : ∃ arcs, arcs = ps.map sel := ⟨_, rfl⟩
  have hfrom : arcs.map N.rfrom = z :: l := by
    rw [harcs, List.map_map, ← pairs_closed_fst z l, ← hps]
    exact List.map_congr_left (fun p hp => (hsp p hp).2.1)
  have hto : arcs.map N.rto = l ++ [z] := by
    rw [harcs, List.map_map, ← pairs_closed_snd z l, ← hps]
    exact List.map_congr_left (fun p hp => (hsp p hp).2.2.1)
  have hnodup : arcs.Nodup := by
    have : (arcs.map N.rfrom).Nodup := by rw [hfrom]; exact hnd
    exact this.of_map _
  have hav : ∀ a ∈ arcs, N.avail x a := by
    intro a ha; rw [harcs] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (hsp p hp).1
  have hmargsum : (arcs.map (N.marg x)).sum = wt (N.rwt x) (z :: (l ++ [z])) := by
    unfold wt; rw [← hps, harcs, List.map_map]
    congr 1; exact List.map_congr_left (fun p hp => (hsp p hp).2.2.2)
  -- the augmented flow
  set δ : E → ℤ := (arcs.map chi).sum with hδ
  have hδe : ∀ e, δ e = (if (e, true) ∈ arcs then 1 else 0) - (if (e, false) ∈ arcs then 1 else 0) := by
    intro e
    have : δ e = (arcs.map (fun a => chi a e)).sum := by
      rw [hδ, list_sum_apply, List.map_map]; rfl
    rw [this, ← list_sum_ite_mem arcs hnodup, ← list_sum_ite_mem arcs hnodup, ← lsum_sub]
    congr 1; apply List.map_congr_left; intro a _
    obtain ⟨e', b'⟩ := a
    by_cases h : e' = e
    · subst h; cases b' <;> simp [chi]
    · cases b' <;> simp [chi, h, Ne.symm h]
  have hfeas : N.Feasible b (x + δ) := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have hb := hx.1 e
      have h1 : (e, true) ∈ arcs → x e < N.hi e := fun h => by simpa [avail] using hav _ h
      have h2 : (e, false) ∈ arcs → N.lo e < x e := fun h => by simpa [avail] using hav _ h
      simp only [Pi.add_apply, hδe]
      by_cases ht : (e, true) ∈ arcs
      · have := h1 ht
        by_cases hf : (e, false) ∈ arcs
        · rw [if_pos ht, if_pos hf]; constructor <;> omega
        · rw [if_pos ht, if_neg hf]; constructor <;> omega
      · by_cases hf : (e, false) ∈ arcs
        · have := h2 hf; rw [if_neg ht, if_pos hf]; constructor <;> omega
        · rw [if_neg ht, if_neg hf]; constructor <;> omega
    · rw [netOut_add, hx.2 v, hδ, netOut_list_sum, List.map_map]
      have : (arcs.map ((fun f => N.netOut f v) ∘ chi)).sum =
          ((arcs.map N.rfrom).map (fun b => if b = v then (1 : ℤ) else 0)).sum -
          ((arcs.map N.rto).map (fun b => if b = v then (1 : ℤ) else 0)).sum := by
        rw [List.map_map, List.map_map, ← lsum_sub]
        congr 1; apply List.map_congr_left; intro a _
        simp [netOut_chi]
      rw [this, hfrom, hto, list_sum_ite_eq, list_sum_ite_eq]
      have hp : (z :: l).Perm (l ++ [z]) := by
        simpa using (List.perm_append_comm (l₁ := [z]) (l₂ := l))
      rw [hp.count_eq]; ring
  -- the cost drops
  have hcost : N.cost (x + δ) - N.cost x ≤ (arcs.map (N.marg x)).sum := by
    have hR : (arcs.map (N.marg x)).sum =
        ∑ e, ((if (e, true) ∈ arcs then N.marg x (e, true) else 0) +
          (if (e, false) ∈ arcs then N.marg x (e, false) else 0)) := by
      rw [← List.sum_toFinset _ hnodup, show arcs.toFinset = univ.filter (· ∈ arcs) by ext; simp,
        Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
    rw [hR, cost, cost, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro e _
    have h2 := arc_two (N.conv e) (x e)
    simp only [Pi.add_apply, hδe, marg, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring_nf at h2 ⊢ <;> linarith
  have := hopt _ hfeas
  linarith [hmargsum, hcost, hw]

/-- Optimality gives node potentials with reduced-cost optimality on every residual arc. -/
theorem optimal_potential (b : V → ℤ) (x : E → ℤ) (hx : N.Feasible b x)
    (hopt : ∀ y, N.Feasible b y → N.cost x ≤ N.cost y) :
    ∃ p : V → ℝ, ∀ e,
      (x e < N.hi e → p (N.tgt e) - p (N.src e) ≤ N.φ e (x e + 1) - N.φ e (x e)) ∧
      (N.lo e < x e → p (N.src e) - p (N.tgt e) ≤ N.φ e (x e - 1) - N.φ e (x e)) := by
  obtain ⟨p, hp⟩ := potential_exists (N.no_neg_cycle b x hx hopt)
  refine ⟨p, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have ha : N.avail x (e, true) := by simpa [avail] using h
    have h1 := hp _ _ ⟨(e, true), ha, rfl, rfl⟩
    have h2 := N.rwt_le x _ ha
    simp only [rfrom, rto, marg, ↓reduceIte] at h1 h2
    linarith
  · have ha : N.avail x (e, false) := by simpa [avail] using h
    have h1 := hp _ _ ⟨(e, false), ha, rfl, rfl⟩
    have h2 := N.rwt_le x _ ha
    simp only [rfrom, rto, marg, Bool.false_eq_true, ↓reduceIte] at h1 h2
    linarith

/-- Reduced-cost optimality is a global lower bound: for every bounded `y`,
`cost y - cost x ≥ ∑ₑ (y e - x e) (p (tgt e) - p (src e))`. -/
theorem cost_ge (x : E → ℤ) (p : V → ℝ)
    (hp : ∀ e,
      (x e < N.hi e → p (N.tgt e) - p (N.src e) ≤ N.φ e (x e + 1) - N.φ e (x e)) ∧
      (N.lo e < x e → p (N.src e) - p (N.tgt e) ≤ N.φ e (x e - 1) - N.φ e (x e)))
    (y : E → ℤ) (hy : N.Bounded y) :
    ∑ e, ((y e : ℝ) - x e) * (p (N.tgt e) - p (N.src e)) ≤ N.cost y - N.cost x := by
  unfold cost; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro e _
  obtain ⟨h1, h2⟩ := arc_lb (N.conv e) (x e) (y e)
  rcases lt_trichotomy (y e) (x e) with hlt | heq | hgt
  · have hlo : N.lo e < x e := by have := (hy e).1; omega
    have hq := (hp e).2 hlo
    have hd : (0 : ℝ) ≤ (x e : ℝ) - y e := by
      have : (y e : ℝ) < x e := by exact_mod_cast hlt
      linarith
    have h3 := h2 hlt
    have h4 := mul_le_mul_of_nonneg_left hq hd
    nlinarith
  · rw [heq]; simp
  · have hhi : x e < N.hi e := by have := (hy e).2; omega
    have hq := (hp e).1 hhi
    have hd : (0 : ℝ) ≤ (y e : ℝ) - x e := by
      have : (x e : ℝ) < y e := by exact_mod_cast hgt
      linarith
    have h3 := h1 hgt
    have h4 := mul_le_mul_of_nonneg_left hq hd
    nlinarith

/-- summation by parts on the network -/
lemma sum_pot (d : E → ℤ) (p : V → ℝ) :
    ∑ e, (d e : ℝ) * (p (N.tgt e) - p (N.src e)) = -∑ v, p v * (N.netOut d v : ℝ) := by
  unfold netOut
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro e _
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq]
  ring

end Net

import Paper3lean.Flow

/-!
# Proposition 1: a single adjustable stage per subsystem admits linear prices

Each subsystem `j` runs `u j t ∈ {0,…,n_j}` units in period `t`; its bin (or throughput target)
constrains the prefix sums `∑_{k ≤ t} u j k ∈ [lo_j t, hi_j t]`; its cost is `∑ₜ f_{j,t}(u j t)`
with each `f_{j,t}` discrete convex. All units have the same power, so aggregate power is (an
affine image of) `∑ⱼ u j`, and the VPP target fixes `∑ⱼ u j t = P t`.

Theorem `linear_price_exists`: every optimal allocation is supported by a period price vector
`q`, i.e. every subsystem (hence every mine, `mine_best_response`) is at a best response to `q`.
`equilibrium_exists`: whenever the target is feasible, such a linear-price equilibrium exists.

Proof: the allocation problem is a separable convex-cost flow on a chain network
(source → chain nodes `(j,T-1) → … → (j,0)` carrying prefix sums, chain node `(j,t)` → period
node `t` carrying `u j t`). Optimality gives node potentials (`Net.optimal_potential`), and the
period-node potentials relative to the source are the prices (`Net.cost_ge`, `Net.sum_pot`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset

namespace Prop1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}

/-- one subsystem with a single adjustable stage -/
structure Sub (T : ℕ) where
  n : ℤ
  lo : Fin T → ℤ
  hi : Fin T → ℤ
  f : Fin T → ℤ → ℝ
  conv : ∀ t, DConvex (f t)

/-- prefix sum `∑_{k ≤ t} u k` -/
def pre (u : Fin T → ℤ) (t : Fin T) : ℤ := ∑ k, if k.val ≤ t.val then u k else 0

def Sub.Mem (S : Sub T) (u : Fin T → ℤ) : Prop :=
  (∀ t, 0 ≤ u t ∧ u t ≤ S.n) ∧ ∀ t, S.lo t ≤ pre u t ∧ pre u t ≤ S.hi t

def Sub.cost (S : Sub T) (u : Fin T → ℤ) : ℝ := ∑ t, S.f t (u t)

/-! ### prefix sums -/

lemma pre_rec (u : Fin T → ℤ) (t : Fin T) :
    pre u t = u t + ∑ s : Fin T, if s.val + 1 = t.val then pre u s else 0 := by
  by_cases h0 : t.val = 0
  · rw [Finset.sum_eq_zero (fun s _ => by rw [if_neg (by omega)]), add_zero]
    unfold pre
    rw [Finset.sum_eq_single t (fun k _ hk => by
      rw [if_neg]; intro hle; exact hk (Fin.ext (by omega))) (by simp)]
    simp
  · obtain ⟨s0, hs0⟩ : ∃ s0 : Fin T, s0.val + 1 = t.val := ⟨⟨t.val - 1, by omega⟩, by simp; omega⟩
    rw [Finset.sum_eq_single s0 (fun s _ hs => by
      rw [if_neg]; intro h; exact hs (Fin.ext (by omega))) (by simp)]
    rw [if_pos hs0]
    unfold pre
    rw [show (∑ k : Fin T, if k.val ≤ t.val then u k else 0) =
        ∑ k : Fin T, ((if k = t then u k else 0) + if k.val ≤ s0.val then u k else 0) from
      Finset.sum_congr rfl (fun k _ => by
        by_cases hk : k = t
        · subst hk; rw [if_pos le_rfl, if_pos rfl, if_neg (by omega)]; ring
        · have : k.val ≠ t.val := fun h => hk (Fin.ext h)
          rw [if_neg hk, zero_add]
          split_ifs <;> first | rfl | omega)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

lemma pre_eq_of_rec (u y : Fin T → ℤ)
    (h : ∀ t, y t = u t + ∑ s : Fin T, if s.val + 1 = t.val then y s else 0) :
    ∀ t, y t = pre u t := by
  suffices ∀ k, ∀ t : Fin T, t.val = k → y t = pre u t from fun t => this _ t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t ht
    rw [h t, pre_rec u t]
    congr 1
    apply Finset.sum_congr rfl; intro s _
    split_ifs with hs
    · exact ih s.val (by omega) s rfl
    · rfl

/-! ### the chain network -/

abbrev Node (ι : Type*) (T : ℕ) := Option ((ι × Fin T) ⊕ Fin T)
abbrev Arc (ι : Type*) (T : ℕ) := (ι × Fin T) ⊕ (ι × Fin T)

def chain (j : ι) (t : Fin T) : Node ι T := some (Sum.inl (j, t))
def per (t : Fin T) : Node ι T := some (Sum.inr t)

/-- the node feeding chain node `(j,t)`: `(j,t+1)`, or the source for the last period -/
def nxt (j : ι) (t : Fin T) : Node ι T :=
  if h : t.val + 1 < T then chain j ⟨t.val + 1, h⟩ else none

lemma nxt_ne_per (j : ι) (s t : Fin T) : nxt j s ≠ per t := by
  unfold nxt chain per; split_ifs <;> simp

lemma nxt_eq_chain (j j' : ι) (s t : Fin T) : nxt j' s = chain j t ↔ j' = j ∧ s.val + 1 = t.val := by
  unfold nxt chain
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp; intro _; have := t.isLt; omega

def net (S : ι → Sub T) : Net (Node ι T) (Arc ι T) where
  src := fun e => match e with
    | Sum.inl (j, t) => nxt j t
    | Sum.inr (j, t) => chain j t
  tgt := fun e => match e with
    | Sum.inl (j, t) => chain j t
    | Sum.inr (_, t) => per t
  lo := fun e => match e with
    | Sum.inl (j, t) => (S j).lo t
    | Sum.inr _ => 0
  hi := fun e => match e with
    | Sum.inl (j, t) => (S j).hi t
    | Sum.inr (j, _) => (S j).n
  φ := fun e => match e with
    | Sum.inl _ => fun _ => 0
    | Sum.inr (j, t) => (S j).f t
  conv := fun e => match e with
    | Sum.inl _ => fun _ => by simp
    | Sum.inr (j, t) => (S j).conv t

/-- supplies: the source ships the total target, period `t` absorbs `P t` -/
def supply (P : Fin T → ℤ) : Node ι T → ℤ
  | none => ∑ t, P t
  | some (Sum.inl _) => 0
  | some (Sum.inr t) => -P t

/-- flow induced by an allocation -/
def flow (u : ι → Fin T → ℤ) : Arc ι T → ℤ
  | Sum.inl (j, t) => pre (u j) t
  | Sum.inr (j, t) => u j t

variable (S : ι → Sub T)

lemma netOut_eq (x : Arc ι T → ℤ) (v : Node ι T) :
    (net S).netOut x v = (∑ e, if (net S).src e = v then x e else 0) -
      ∑ e, if (net S).tgt e = v then x e else 0 := by
  unfold Net.netOut
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

lemma netOut_chain (x : Arc ι T → ℤ) (j : ι) (t : Fin T) :
    (net S).netOut x (chain j t) = x (Sum.inr (j, t)) +
      (∑ s : Fin T, if s.val + 1 = t.val then x (Sum.inl (j, s)) else 0) - x (Sum.inl (j, t)) := by
  rw [netOut_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, net, nxt_eq_chain]
  have e1 : ∀ (j' : ι) (s : Fin T), (chain j' s : Node ι T) = chain j t ↔ j' = j ∧ s = t := by
    intro j' s; simp [chain]
  have e2 : ∀ s : Fin T, (per s : Node ι T) ≠ chain j t := by intro s; simp [per, chain]
  simp only [e1, e2, if_false, Finset.sum_const_zero, add_zero, ite_and]
  simp [Finset.sum_ite_eq']
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  ring

lemma netOut_per (x : Arc ι T → ℤ) (t : Fin T) :
    (net S).netOut x (per t) = -∑ j, x (Sum.inr (j, t)) := by
  rw [netOut_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, net, nxt_ne_per]
  have e1 : ∀ (j' : ι) (s : Fin T), (chain j' s : Node ι T) ≠ per t := by
    intro j' s; simp [chain, per]
  have e2 : ∀ s : Fin T, (per s : Node ι T) = per t ↔ s = t := by intro s; simp [per]
  simp only [e1, e2, if_false, Finset.sum_const_zero]
  simp [Finset.sum_ite_eq']

lemma netOut_balance (x : Arc ι T → ℤ) : ∑ v, (net S).netOut x v = 0 := by
  unfold Net.netOut
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

lemma netOut_source (x : Arc ι T → ℤ) :
    (net S).netOut x none = -(∑ p : ι × Fin T, (net S).netOut x (chain p.1 p.2)) -
      ∑ t, (net S).netOut x (per t) := by
  have := netOut_balance S x
  rw [Fintype.sum_option, Fintype.sum_sum_type] at this
  simp only [chain, per]
  linarith

lemma netOut_flow_chain (u : ι → Fin T → ℤ) (j : ι) (t : Fin T) :
    (net S).netOut (flow u) (chain j t) = 0 := by
  rw [netOut_chain]; simp only [flow]; rw [pre_rec (u j) t]; ring

lemma netOut_flow_per (u : ι → Fin T → ℤ) (t : Fin T) :
    (net S).netOut (flow u) (per t) = -∑ j, u j t := by
  rw [netOut_per]; rfl

lemma netOut_flow_source (u : ι → Fin T → ℤ) :
    (net S).netOut (flow u) none = ∑ t, ∑ j, u j t := by
  rw [netOut_source]; simp [netOut_flow_chain, netOut_flow_per]

lemma cost_flow (u : ι → Fin T → ℤ) : (net S).cost (flow u) = ∑ j, (S j).cost (u j) := by
  unfold Net.cost Sub.cost
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [net, flow]

lemma bounded_flow (u : ι → Fin T → ℤ) (hu : ∀ j, (S j).Mem (u j)) : (net S).Bounded (flow u) := by
  intro e
  rcases e with ⟨j, t⟩ | ⟨j, t⟩
  · exact (hu j).2 t
  · exact (hu j).1 t

/-! ### the proposition -/

/-- **Proposition 1.** Every optimal allocation is supported by linear period prices. -/
theorem linear_price_exists (P : Fin T → ℤ) (u : ι → Fin T → ℤ)
    (hu : ∀ j, (S j).Mem (u j)) (hP : ∀ t, ∑ j, u j t = P t)
    (hopt : ∀ v : ι → Fin T → ℤ, (∀ j, (S j).Mem (v j)) → (∀ t, ∑ j, v j t = P t) →
      ∑ j, (S j).cost (u j) ≤ ∑ j, (S j).cost (v j)) :
    ∃ q : Fin T → ℝ, ∀ j, ∀ v, (S j).Mem v →
      (S j).cost (u j) - ∑ t, q t * u j t ≤ (S j).cost v - ∑ t, q t * v t := by
  -- the induced flow is feasible and optimal
  have hfeas : (net S).Feasible (supply P) (flow u) := by
    refine ⟨bounded_flow S u hu, fun v => ?_⟩
    rcases v with _ | ⟨⟨j, t⟩ | t⟩
    · rw [netOut_flow_source]; simp only [supply]
      exact Finset.sum_congr rfl (fun t _ => hP t)
    · exact netOut_flow_chain S u j t
    · rw [show (some (Sum.inr t) : Node ι T) = per t from rfl, netOut_flow_per]
      simp [supply, per, hP t]
  have hoptf : ∀ y, (net S).Feasible (supply P) y → (net S).cost (flow u) ≤ (net S).cost y := by
    intro y hy
    set v : ι → Fin T → ℤ := fun j t => y (Sum.inr (j, t)) with hv
    have hpre : ∀ j t, y (Sum.inl (j, t)) = pre (v j) t := by
      intro j
      refine pre_eq_of_rec (v j) (fun t => y (Sum.inl (j, t))) (fun t => ?_)
      have h := hy.2 (chain j t)
      rw [netOut_chain] at h
      simp only [supply, chain] at h
      simp only [hv]; linarith
    have hvm : ∀ j, (S j).Mem (v j) := by
      intro j
      refine ⟨fun t => hy.1 (Sum.inr (j, t)), fun t => ?_⟩
      rw [← hpre]; exact hy.1 (Sum.inl (j, t))
    have hvP : ∀ t, ∑ j, v j t = P t := by
      intro t
      have h := hy.2 (per t)
      rw [netOut_per] at h
      simp only [supply, per] at h
      linarith
    have hyc : (net S).cost y = ∑ j, (S j).cost (v j) := by
      have : y = flow v := by
        funext e; rcases e with ⟨j, t⟩ | ⟨j, t⟩
        · exact hpre j t
        · rfl
      rw [this, cost_flow]
    rw [cost_flow, hyc]
    exact hopt v hvm hvP
  obtain ⟨p, hp⟩ := (net S).optimal_potential (supply P) (flow u) hfeas hoptf
  refine ⟨fun t => p (per t) - p none, fun j v hv => ?_⟩
  set w : ι → Fin T → ℤ := Function.update u j v with hw
  have hwm : ∀ j', (S j').Mem (w j') := by
    intro j'; by_cases h : j' = j
    · subst h; simp [hw, hv]
    · simp [hw, h, hu j']
  have hge := (net S).cost_ge (flow u) p hp (flow w) (bounded_flow S w hwm)
  -- left side: summation by parts
  have hsum := (net S).sum_pot (flow w - flow u) p
  have hcast : ∀ e, (((flow w - flow u) e : ℤ) : ℝ) = (flow w e : ℝ) - flow u e := by
    intro e; simp
  simp only [hcast] at hsum
  rw [hsum] at hge
  have hd : ∀ x : Node ι T, (net S).netOut (flow w - flow u) x =
      (net S).netOut (flow w) x - (net S).netOut (flow u) x := by
    intro x
    have := (net S).netOut_add (flow w - flow u) (flow u) x
    rw [sub_add_cancel] at this; linarith
  rw [Fintype.sum_option, Fintype.sum_sum_type] at hge
  simp only [hd] at hge
  have hc : ∀ q : ι × Fin T, (net S).netOut (flow w) (some (Sum.inl q)) -
      (net S).netOut (flow u) (some (Sum.inl q)) = 0 := by
    intro q
    rw [show (some (Sum.inl q) : Node ι T) = chain q.1 q.2 from rfl, netOut_flow_chain,
      netOut_flow_chain]; simp
  simp only [hc, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at hge
  simp only [show ∀ t : Fin T, (some (Sum.inr t) : Node ι T) = per t from fun _ => rfl,
    netOut_flow_per, netOut_flow_source] at hge
  -- the column sums of `w` differ from those of `u` only in row `j`
  have hcol : ∀ t, ∑ j', w j' t = ∑ j', u j' t + (v t - u j t) := by
    intro t
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have : ∑ x ∈ univ.erase j, w x t = ∑ x ∈ univ.erase j, u x t :=
      Finset.sum_congr rfl (fun x hx => by simp [hw, Finset.ne_of_mem_erase hx])
    rw [this]; simp [hw]; ring
  have hcostw : ∑ j', (S j').cost (w j') = ∑ j', (S j').cost (u j') + ((S j).cost v - (S j).cost (u j)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have : ∑ x ∈ univ.erase j, (S x).cost (w x) = ∑ x ∈ univ.erase j, (S x).cost (u x) :=
      Finset.sum_congr rfl (fun x hx => by simp [hw, Finset.ne_of_mem_erase hx])
    rw [this]; simp [hw]; ring
  rw [cost_flow, cost_flow, hcostw] at hge
  simp only [hcol] at hge
  push_cast at hge
  have e1 : ∑ t, (p (per t) - p none) * ((v t : ℝ) - u j t) =
      -(p none * (∑ t, (∑ j', (u j' t : ℝ) + (v t - u j t)) - ∑ t, ∑ j', (u j' t : ℝ)) +
        (0 + ∑ t, p (per t) * (-(∑ j', (u j' t : ℝ) + (v t - u j t)) - -∑ j', (u j' t : ℝ)))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, zero_add, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  have key : ∑ t, (p (per t) - p none) * ((v t : ℝ) - u j t) ≤ (S j).cost v - (S j).cost (u j) := by
    rw [e1]; linarith [hge]
  have e2 : ∑ t, (p (per t) - p none) * ((v t : ℝ) - u j t) =
      ∑ t, (p (per t) - p none) * v t - ∑ t, (p (per t) - p none) * u j t := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro t _; ring
  linarith

/-- A mine owning several subsystems is then also at a best response. -/
theorem mine_best_response (q : Fin T → ℝ) (u : ι → Fin T → ℤ)
    (hq : ∀ j, ∀ v, (S j).Mem v →
      (S j).cost (u j) - ∑ t, q t * u j t ≤ (S j).cost v - ∑ t, q t * v t)
    (J : Finset ι) (v : ι → Fin T → ℤ) (hv : ∀ j ∈ J, (S j).Mem (v j)) :
    ∑ j ∈ J, ((S j).cost (u j) - ∑ t, q t * u j t) ≤ ∑ j ∈ J, ((S j).cost (v j) - ∑ t, q t * v j t) :=
  Finset.sum_le_sum (fun j hj => hq j (v j) (hv j hj))

/-- **Existence.** If the target is feasible, a linear-price equilibrium exists. -/
theorem equilibrium_exists (P : Fin T → ℤ) (u₀ : ι → Fin T → ℤ)
    (hu₀ : ∀ j, (S j).Mem (u₀ j)) (hP₀ : ∀ t, ∑ j, u₀ j t = P t) :
    ∃ (u : ι → Fin T → ℤ) (q : Fin T → ℝ), (∀ j, (S j).Mem (u j)) ∧ (∀ t, ∑ j, u j t = P t) ∧
      ∀ j, ∀ v, (S j).Mem v → (S j).cost (u j) - ∑ t, q t * u j t ≤ (S j).cost v - ∑ t, q t * v t := by
  set F : Set (ι → Fin T → ℤ) := {u | (∀ j, (S j).Mem (u j)) ∧ ∀ t, ∑ j, u j t = P t}
  have hF : F.Finite := by
    refine (Set.finite_Icc (0 : ι → Fin T → ℤ) (fun j _ => (S j).n)).subset ?_
    intro u hu
    exact ⟨fun j t => ((hu.1 j).1 t).1, fun j t => ((hu.1 j).1 t).2⟩
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image F (fun u => ∑ j, (S j).cost (u j)) hF
    ⟨u₀, hu₀, hP₀⟩
  obtain ⟨q, hq⟩ := linear_price_exists S P u hu.1 hu.2 (fun v hv hvP => hmin v ⟨hv, hvP⟩)
  exact ⟨u, q, hu.1, hu.2, hq⟩

end Prop1

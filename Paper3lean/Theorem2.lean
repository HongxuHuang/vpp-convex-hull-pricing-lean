import Paper3lean.Perturb

/-!
# Theorem 2: uplift bound with constant `m` under the integer decomposition property

Mines `i : ι`, each with a finite plan set `X i ⊆ ℤᵐ` (plans written in commodity space) and an
arbitrary cost `c i`. A *fractional solution* puts convex weights `w i` on `X i`; its value
`val` is the Dantzig–Wolfe master objective and `agg` its aggregate. `Z_LD` is the minimum of
`val` over fractional solutions meeting the target, so a bound for *every* fractional solution
bounds `Z_IP - Z_LD`.

1. `shapley_folkman_cost`: every fractional solution can be replaced by one with the same
   aggregate, no larger value, and at most `m` mines with more than one plan in the support.
2. `uplift_bound_idp` (**Theorem 2**): under IDP, some integer solution meeting the target costs
   at most `val w + m · D`, where `D` bounds every mine's cost range.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset Classical

variable {ι : Type*} [Fintype ι] {m : ℕ}

def toR (x : Fin m → ℤ) : Fin m → ℝ := fun j => (x j : ℝ)

lemma toR_sub (x y : Fin m → ℤ) : toR (x - y) = toR x - toR y := by
  funext j; simp [toR]

lemma toR_sum {α : Type*} (s : Finset α) (f : α → Fin m → ℤ) :
    toR (∑ a ∈ s, f a) = ∑ a ∈ s, toR (f a) := by
  funext j; simp [toR, Finset.sum_apply]

variable (X : ι → Finset (Fin m → ℤ))

/-- convex weights on each mine's plan set -/
def Valid (w : ι → (Fin m → ℤ) → ℝ) : Prop :=
  (∀ i, ∀ x ∈ X i, 0 ≤ w i x) ∧ ∀ i, ∑ x ∈ X i, w i x = 1

def agg (w : ι → (Fin m → ℤ) → ℝ) : Fin m → ℝ := ∑ i, ∑ x ∈ X i, w i x • toR x

def mval (c : ι → (Fin m → ℤ) → ℝ) (w : ι → (Fin m → ℤ) → ℝ) : ℝ :=
  ∑ i, ∑ x ∈ X i, w i x * c i x

def supp (w : ι → (Fin m → ℤ) → ℝ) (i : ι) : Finset (Fin m → ℤ) :=
  (X i).filter (fun x => w i x ≠ 0)

/-- mines whose weight is split over two or more plans -/
def fracSet (w : ι → (Fin m → ℤ) → ℝ) : Finset ι := univ.filter (fun i => 1 < (supp X w i).card)

def suppSize (w : ι → (Fin m → ℤ) → ℝ) : ℕ := ∑ i, (supp X w i).card

/-- Integer decomposition property, stated with convex weights. -/
def IDP : Prop :=
  ∀ (F : Finset ι) (w : ι → (Fin m → ℤ) → ℝ), (∀ i ∈ F, ∀ x ∈ X i, 0 ≤ w i x) →
    (∀ i ∈ F, ∑ x ∈ X i, w i x = 1) → ∀ b : Fin m → ℤ,
    ∑ i ∈ F, ∑ x ∈ X i, w i x • toR x = toR b →
    ∃ z : ι → (Fin m → ℤ), (∀ i ∈ F, z i ∈ X i) ∧ ∑ i ∈ F, z i = b

/-- Moving weight `a` from `q` to `p` inside one mine. -/
lemma sum_pert {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module ℝ M] (S : Finset α) (w : α → ℝ)
    (a : ℝ) {p q : α} (hp : p ∈ S) (hq : q ∈ S) (f : α → M) :
    ∑ x ∈ S, (w x + a * ((if x = p then 1 else 0) - (if x = q then 1 else 0))) • f x =
      ∑ x ∈ S, w x • f x + a • (f p - f q) := by
  simp only [add_smul, Finset.sum_add_distrib, mul_sub, sub_smul, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', hp, hq, ite_true,
    smul_sub]

theorem shapley_folkman_cost (c : ι → (Fin m → ℤ) → ℝ) (w : ι → (Fin m → ℤ) → ℝ)
    (hw : Valid X w) :
    ∃ w', Valid X w' ∧ agg X w' = agg X w ∧ mval X c w' ≤ mval X c w ∧
      (fracSet X w').card ≤ m := by
  induction hn : suppSize X w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases hF : (fracSet X w).card ≤ m
  · exact ⟨w, hw, rfl, le_rfl, hF⟩
  push Not at hF
  set F := fracSet X w with hFdef
  have hpq : ∀ i ∈ F, ∃ p ∈ supp X w i, ∃ q ∈ supp X w i, p ≠ q := fun i hi =>
    Finset.one_lt_card.mp (Finset.mem_filter.mp hi).2
  choose! p hp q hq hpq using hpq
  have hpX : ∀ i ∈ F, p i ∈ X i := fun i hi => (Finset.mem_filter.mp (hp i hi)).1
  have hqX : ∀ i ∈ F, q i ∈ X i := fun i hi => (Finset.mem_filter.mp (hq i hi)).1
  have hpw : ∀ i ∈ F, 0 < w i (p i) := fun i hi =>
    lt_of_le_of_ne (hw.1 i _ (hpX i hi)) (Ne.symm (Finset.mem_filter.mp (hp i hi)).2)
  have hqw : ∀ i ∈ F, 0 < w i (q i) := fun i hi =>
    lt_of_le_of_ne (hw.1 i _ (hqX i hi)) (Ne.symm (Finset.mem_filter.mp (hq i hi)).2)
  obtain ⟨g, hg0, i0, hi0F, hgi0⟩ := exists_relation F (fun i => toR (p i) - toR (q i)) hF
  set s := ∑ i ∈ F, g i * (c i (p i) - c i (q i)) with hs
  set e : ℝ := if s ≤ 0 then 1 else -1 with he
  have hes : e * s ≤ 0 := by
    by_cases h : s ≤ 0
    · simp [he, h]
    · simp [he, h]; linarith
  have he0 : e ≠ 0 := by by_cases h : s ≤ 0 <;> simp [he, h]
  set G : ι → ℝ := fun i => if i ∈ F then e * g i else 0 with hG
  -- ratio test over the entries (i, p i) and (i, q i), i ∈ F
  obtain ⟨t, ht0, htnn, k, hkS, hkneg, hk0⟩ := exists_step (F ×ˢ (univ : Finset Bool))
    (fun k => if k.2 then w k.1 (p k.1) else w k.1 (q k.1))
    (fun k => if k.2 then G k.1 else -G k.1)
    (by
      rintro ⟨i, b⟩ hk
      have hi := (Finset.mem_product.mp hk).1
      cases b
      · exact (hqw i hi).le
      · exact (hpw i hi).le)
    (by
      have hG0 : G i0 ≠ 0 := by simp [hG, hi0F, he0, hgi0]
      rcases lt_or_gt_of_ne hG0 with h | h
      · exact ⟨(i0, true), Finset.mem_product.mpr ⟨hi0F, Finset.mem_univ _⟩, by simpa using h⟩
      · exact ⟨(i0, false), Finset.mem_product.mpr ⟨hi0F, Finset.mem_univ _⟩, by simpa using h⟩)
  set w' : ι → (Fin m → ℤ) → ℝ := fun i x =>
    w i x + t * G i * ((if x = p i then 1 else 0) - (if x = q i then 1 else 0)) with hw'
  -- per-mine sums
  have hsum : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (f : ι → (Fin m → ℤ) → M) (i : ι),
      ∑ x ∈ X i, w' i x • f i x = ∑ x ∈ X i, w i x • f i x + (t * G i) • (f i (p i) - f i (q i)) := by
    intro M _ _ f i
    by_cases hi : i ∈ F
    · simp only [hw']
      exact sum_pert (X i) (w i) (t * G i) (hpX i hi) (hqX i hi) (f i)
    · have : G i = 0 := by simp [hG, hi]
      simp [hw', this]
  have hGout : ∀ i, i ∉ F → G i = 0 := fun i hi => by simp [hG, hi]
  -- validity
  have hvalid : Valid X w' := by
    refine ⟨fun i x hx => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ F
      · by_cases hxp : x = p i
        · subst hxp
          have := htnn (i, true) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
          simp only [hw']
          simp [hpq i hi]
          simpa using this
        · by_cases hxq : x = q i
          · subst hxq
            have := htnn (i, false) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
            simp only [hw']
            simp [hxp]
            simp at this; linarith
          · simp only [hw', if_neg hxp, if_neg hxq, sub_zero, mul_zero, add_zero]
            exact hw.1 i x hx
      · simp only [hw', hGout i hi, mul_zero, zero_mul, add_zero]
        exact hw.1 i x hx
    · have := hsum (fun _ _ => (1 : ℝ)) i
      simp only [smul_eq_mul, mul_one, sub_self] at this
      rw [this, hw.2 i]; ring
  -- aggregate unchanged
  have hagg : agg X w' = agg X w := by
    unfold agg
    simp only [hsum (fun _ x => toR x), Finset.sum_add_distrib]
    have : ∑ i, (t * G i) • (toR (p i) - toR (q i)) = 0 := by
      have h1 : ∀ i, (t * G i) • (toR (p i) - toR (q i)) =
          if i ∈ F then (t * e) • (g i • (toR (p i) - toR (q i))) else 0 := by
        intro i; by_cases hi : i ∈ F <;> simp [hG, hi, mul_smul, mul_assoc]
      simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
      rw [hg0, smul_zero]
    rw [this, add_zero]
  -- value does not increase
  have hval : mval X c w' ≤ mval X c w := by
    unfold mval
    have h2 := fun i => hsum (fun i x => c i x) i
    simp only [smul_eq_mul] at h2
    simp only [h2, Finset.sum_add_distrib]
    have : ∑ i, t * G i * (c i (p i) - c i (q i)) = t * (e * s) := by
      have h1 : ∀ i, t * G i * (c i (p i) - c i (q i)) =
          if i ∈ F then t * e * (g i * (c i (p i) - c i (q i))) else 0 := by
        intro i; by_cases hi : i ∈ F <;> simp [hG, hi]; ring
      simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← hs]
      ring
    rw [this]
    nlinarith
  -- support shrinks
  have hsub : ∀ i, supp X w' i ⊆ supp X w i := by
    intro i x hx
    obtain ⟨hxX, hx0⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxX, fun hw0 => hx0 ?_⟩
    by_cases hi : i ∈ F
    · by_cases hxp : x = p i
      · subst hxp; exact absurd hw0 (hpw i hi).ne'
      · by_cases hxq : x = q i
        · subst hxq; exact absurd hw0 (hqw i hi).ne'
        · simp [hw', hxp, hxq, hw0]
    · simp [hw', hGout i hi, hw0]
  have hlt : suppSize X w' < n := by
    rw [← hn]
    unfold suppSize
    apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hsub i))
    obtain ⟨i, b⟩ := k
    have hi := (Finset.mem_product.mp hkS).1
    refine ⟨i, Finset.mem_univ _, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset (hsub i)]
    cases b
    · refine ⟨q i, hq i hi, fun hmem => (Finset.mem_filter.mp hmem).2 ?_⟩
      simp only [hw']
      simp [Ne.symm (hpq i hi)]
      simp at hk0; linarith
    · refine ⟨p i, hp i hi, fun hmem => (Finset.mem_filter.mp hmem).2 ?_⟩
      simp only [hw']
      simp [hpq i hi]
      simpa using hk0
  obtain ⟨w'', h1, h2, h3, h4⟩ := ih _ hlt w' hvalid rfl
  exact ⟨w'', h1, h2.trans hagg, h3.trans hval, h4⟩

/-- A mine outside the fractional set puts all its weight on one plan. -/
lemma pure_of_not_frac (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w) (i : ι)
    (hi : i ∉ fracSet X w) :
    ∃ x ∈ X i, w i x = 1 ∧ ∀ y ∈ X i, y ≠ x → w i y = 0 := by
  have hcard : (supp X w i).card ≤ 1 := by
    by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hs1 : ∑ x ∈ supp X w i, w i x = 1 := by
    unfold supp; rw [Finset.sum_filter_ne_zero, hw.2 i]
  have hne : (supp X w i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs1; exact zero_ne_one hs1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
  have hxs : x ∈ supp X w i := by rw [hx]; exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_filter.mp hxs).1, by rw [hx, Finset.sum_singleton] at hs1; exact hs1, ?_⟩
  intro y hy hyx
  by_contra h
  have : y ∈ supp X w i := Finset.mem_filter.mpr ⟨hy, h⟩
  rw [hx, Finset.mem_singleton] at this
  exact hyx this

/-- **Theorem 2.** Under IDP, for any fractional solution `w` meeting the integer target `b`,
there is an integer solution meeting `b` whose cost exceeds `val w` by at most `m · D`. -/
theorem uplift_bound_idp (c : ι → (Fin m → ℤ) → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, c i x ≤ c i y + D) (hidp : IDP X)
    (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w) (b : Fin m → ℤ) (hb : agg X w = toR b) :
    ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ ∑ i, z i = b ∧
      ∑ i, c i (z i) ≤ mval X c w + m * D := by
  obtain ⟨w', hw', hagg, hval, hcard⟩ := shapley_folkman_cost X c w hw
  set F := fracSet X w'
  have hpure : ∀ i, i ∉ F → ∃ x ∈ X i, w' i x = 1 ∧ ∀ y ∈ X i, y ≠ x → w' i y = 0 :=
    fun i hi => pure_of_not_frac X w' hw' i hi
  choose! xp hxpX hxp1 hxp0 using hpure
  have hsingle : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (f : ι → (Fin m → ℤ) → M) (i : ι),
      i ∉ F → ∑ x ∈ X i, w' i x • f i x = f i (xp i) := by
    intro M _ _ f i hi
    rw [Finset.sum_eq_single (xp i)]
    · rw [hxp1 i hi, one_smul]
    · intro y hy hyx; rw [hxp0 i hi y hy hyx, zero_smul]
    · intro h; exact absurd (hxpX i hi) h
  set b' := b - ∑ i ∈ Fᶜ, xp i
  have hF' : ∑ i ∈ F, ∑ x ∈ X i, w' i x • toR x = toR b' := by
    have h1 := hagg.trans hb
    unfold agg at h1
    rw [← Finset.sum_add_sum_compl F] at h1
    have h2 : ∑ i ∈ Fᶜ, ∑ x ∈ X i, w' i x • toR x = ∑ i ∈ Fᶜ, toR (xp i) :=
      Finset.sum_congr rfl fun i hi =>
        hsingle (fun _ x => toR x) i (Finset.mem_compl.mp hi)
    rw [h2] at h1
    rw [toR_sub, toR_sum, ← h1]; abel
  obtain ⟨zF, hzFX, hzFsum⟩ := hidp F w' (fun i _ => hw'.1 i) (fun i _ => hw'.2 i) b' hF'
  set z : ι → (Fin m → ℤ) := fun i => if i ∈ F then zF i else xp i with hz
  refine ⟨z, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ F
    · simp [hz, hi, hzFX i hi]
    · simp [hz, hi, hxpX i hi]
  · rw [← Finset.sum_add_sum_compl F]
    have e1 : ∑ i ∈ F, z i = ∑ i ∈ F, zF i :=
      Finset.sum_congr rfl fun i hi => by simp [hz, hi]
    have e2 : ∑ i ∈ Fᶜ, z i = ∑ i ∈ Fᶜ, xp i :=
      Finset.sum_congr rfl fun i hi => by simp [hz, Finset.mem_compl.mp hi]
    rw [e1, e2, hzFsum]; exact sub_add_cancel _ _
  · -- cost
    rw [← Finset.sum_add_sum_compl F]
    have e1 : ∑ i ∈ F, c i (z i) = ∑ i ∈ F, c i (zF i) :=
      Finset.sum_congr rfl fun i hi => by simp [hz, hi]
    have e2 : ∑ i ∈ Fᶜ, c i (z i) = ∑ i ∈ Fᶜ, c i (xp i) :=
      Finset.sum_congr rfl fun i hi => by simp [hz, Finset.mem_compl.mp hi]
    have hv : mval X c w' = ∑ i ∈ F, ∑ x ∈ X i, w' i x * c i x + ∑ i ∈ Fᶜ, c i (xp i) := by
      unfold mval
      rw [← Finset.sum_add_sum_compl F]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hsingle (fun i x => c i x) i (Finset.mem_compl.mp hi)
      simpa [smul_eq_mul] using this
    have hloc : ∀ i ∈ F, c i (zF i) ≤ ∑ x ∈ X i, w' i x * c i x + D := by
      intro i hi
      have hsum1 := hw'.2 i
      calc c i (zF i) = ∑ x ∈ X i, w' i x * c i (zF i) := by
              rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ x ∈ X i, w' i x * (c i x + D) := by
              apply Finset.sum_le_sum
              intro x hx
              exact mul_le_mul_of_nonneg_left (hD i _ (hzFX i hi) x hx) (hw'.1 i x hx)
        _ = ∑ x ∈ X i, w' i x * c i x + D := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    have hFsum : ∑ i ∈ F, c i (zF i) ≤ ∑ i ∈ F, ∑ x ∈ X i, w' i x * c i x + F.card * D := by
      calc ∑ i ∈ F, c i (zF i) ≤ ∑ i ∈ F, (∑ x ∈ X i, w' i x * c i x + D) :=
            Finset.sum_le_sum hloc
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcardD : (F.card : ℝ) * D ≤ m * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD0
    rw [e1, e2]
    linarith

import Paper3lean.Lemma1

/-!
# Lemma 1, second half: zero duality gap for two mines with separable convex costs

Each mine is an integer difference-constraint system on cumulative coordinates (as in
`Lemma1.lean`). Each mine's cost is a sum of terms `h (Y a - Y b)` with `h : ℤ → ℝ` discrete
convex (nondecreasing first differences); per-period stage costs `φ(u_t) = φ(Y_t - Y_{t-1})` are
of this form. Given *any* fractional solution (convex combinations of integer plans of the two
mines summing to the integer target `Z`), there is an integer solution `Y₁ + Y₂ = Z` whose cost
does not exceed the fractional cost. Hence `Z_IP = Z_LD`.

Proof: round mine 1 with a common random threshold, `Y₁(θ) = ⌊y₁ + θ⌋ - ⌊θ⌋`, and set
`Y₂(θ) = Z - Y₁(θ)`. Every difference takes one of two consecutive integer values, so each cost
term is affine in it; averaging over `θ ∈ (0,1]` gives the supporting-line value, which is at
most the fractional cost. Some `θ` is no worse than the average.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set

/-- uniform probability on `(0, 1]` -/
abbrev μu : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure μu :=
  ⟨by simp [Measure.restrict_apply_univ, Real.volume_Ioc]⟩

lemma floor_monotone : Monotone (fun t : ℝ => (⌊t⌋ : ℝ)) :=
  fun _ _ hxy => Int.cast_le.mpr (Int.floor_mono hxy)

lemma integrable_floor_shift (α : ℝ) : Integrable (fun θ => (⌊α + θ⌋ : ℝ)) μu :=
  (Monotone.intervalIntegrable (a := 0) (b := 1)
    (fun x y hxy => floor_monotone (by linarith : α + x ≤ α + y))).1

lemma integral_floor_shift (α : ℝ) : ∫ θ, (⌊α + θ⌋ : ℝ) ∂μu = α := by
  rw [show (∫ θ, (⌊α + θ⌋ : ℝ) ∂μu) = ∫ θ in (0 : ℝ)..1, (⌊α + θ⌋ : ℝ) from
    (intervalIntegral.integral_of_le zero_le_one).symm]
  rw [intervalIntegral.integral_comp_add_left (fun t => (⌊t⌋ : ℝ)) α, add_zero]
  set c : ℝ := (⌊α⌋ : ℝ) + 1 with hc
  have hac : α ≤ c := (Int.lt_floor_add_one α).le
  have hc1 : c ≤ α + 1 := by have := Int.floor_le α; linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => (⌊t⌋ : ℝ)) volume a b :=
    fun a b => floor_monotone.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint α c) (hint c (α + 1))]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    rw [ae_iff]; simp
  have h1 : ∫ t in α..c, (⌊t⌋ : ℝ) = ∫ t in α..c, (⌊α⌋ : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with x hx hmem
    rw [uIoc_of_le hac] at hmem
    have : ⌊x⌋ = ⌊α⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith [Int.floor_le α, hmem.1], lt_of_le_of_ne hmem.2 hx⟩
    rw [this]
  have h2 : ∫ t in c..(α + 1), (⌊t⌋ : ℝ) = ∫ t in c..(α + 1), ((⌊α⌋ : ℝ) + 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hmem
    rw [uIoc_of_le hc1] at hmem
    have : ⌊x⌋ = ⌊α⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith [hmem.1], by linarith [hmem.2, Int.lt_floor_add_one α]⟩
    rw [this]; push_cast; ring
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul, hc]
  ring

/-- the difference of two shifted floors is within one of the true difference -/
lemma floor_shift_diff_bounds (α β θ : ℝ) :
    α - β - 1 < ((⌊α + θ⌋ - ⌊β + θ⌋ : ℤ) : ℝ) ∧ ((⌊α + θ⌋ - ⌊β + θ⌋ : ℤ) : ℝ) < α - β + 1 := by
  have a1 := Int.floor_le (α + θ)
  have a2 := Int.lt_floor_add_one (α + θ)
  have b1 := Int.floor_le (β + θ)
  have b2 := Int.lt_floor_add_one (β + θ)
  push_cast
  constructor <;> linarith

lemma floor_shift_diff_mem (α β θ : ℝ) :
    ⌊α + θ⌋ - ⌊β + θ⌋ = ⌊α - β⌋ ∨ ⌊α + θ⌋ - ⌊β + θ⌋ = ⌊α - β⌋ + 1 := by
  obtain ⟨h1, h2⟩ := floor_shift_diff_bounds α β θ
  have k1 := Int.floor_le (α - β)
  have k2 := Int.lt_floor_add_one (α - β)
  push_cast at h1 h2
  have e1 : ((⌊α - β⌋ - 1 : ℤ) : ℝ) < ((⌊α + θ⌋ - ⌊β + θ⌋ : ℤ) : ℝ) := by push_cast; linarith
  have e2 : ((⌊α + θ⌋ - ⌊β + θ⌋ : ℤ) : ℝ) < ((⌊α - β⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have f1 := Int.cast_lt.mp e1
  have f2 := Int.cast_lt.mp e2
  omega

lemma two_point (h : ℤ → ℝ) {k n : ℤ} (hn : n = k ∨ n = k + 1) :
    h n = h k + (h (k + 1) - h k) * ((n : ℝ) - k) := by
  rcases hn with rfl | rfl
  · simp
  · push_cast; ring

/-- Each cost term, as a function of the threshold, integrates to its supporting-line value. -/
lemma term_integral (α β : ℝ) (h : ℤ → ℝ) :
    Integrable (fun θ => h (⌊α + θ⌋ - ⌊β + θ⌋)) μu ∧
      ∫ θ, h (⌊α + θ⌋ - ⌊β + θ⌋) ∂μu =
        h ⌊α - β⌋ + (h (⌊α - β⌋ + 1) - h ⌊α - β⌋) * (α - β - ⌊α - β⌋) := by
  set k := ⌊α - β⌋
  set s := h (k + 1) - h k
  have hpt : (fun θ => h (⌊α + θ⌋ - ⌊β + θ⌋)) =
      fun θ => h k + s * (((⌊α + θ⌋ : ℝ) - (⌊β + θ⌋ : ℝ)) - k) := by
    funext θ
    rw [two_point h (floor_shift_diff_mem α β θ)]
    push_cast; ring
  have hAB : Integrable (fun θ => (⌊α + θ⌋ : ℝ) - (⌊β + θ⌋ : ℝ)) μu :=
    (integrable_floor_shift α).sub (integrable_floor_shift β)
  have hI : Integrable (fun θ => ((⌊α + θ⌋ : ℝ) - (⌊β + θ⌋ : ℝ)) - k) μu :=
    hAB.sub (integrable_const _)
  have hval : ∫ θ, ((⌊α + θ⌋ : ℝ) - (⌊β + θ⌋ : ℝ) - k) ∂μu = α - β - k := by
    rw [integral_sub hAB (integrable_const _),
      integral_sub (integrable_floor_shift α) (integrable_floor_shift β),
      integral_floor_shift, integral_floor_shift]
    simp
  rw [hpt]
  refine ⟨(integrable_const _).add (hI.const_mul s), ?_⟩
  rw [integral_add (integrable_const _) (hI.const_mul s), integral_const_mul, hval]
  simp

/-- discrete convexity -/
def DConvex (h : ℤ → ℝ) : Prop := ∀ n, h (n + 1) - h n ≤ h (n + 2) - h (n + 1)

lemma slope_mono {h : ℤ → ℝ} (hc : DConvex h) {i j : ℤ} (hij : i ≤ j) :
    h (i + 1) - h i ≤ h (j + 1) - h j := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = i + t := ⟨(j - i).toNat, by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have := hc (i + t)
    rw [show i + (t : ℤ) + 2 = i + t + 1 + 1 by ring] at this
    have ih' := ih (by omega)
    push_cast
    rw [show i + ((t : ℤ) + 1) = i + t + 1 by ring]
    linarith

/-- supporting line of a discrete convex function at any integer -/
lemma support_line {h : ℤ → ℝ} (hc : DConvex h) (k n : ℤ) :
    h k + (h (k + 1) - h k) * ((n : ℝ) - k) ≤ h n := by
  rcases le_total k n with hkn | hnk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = k + j := ⟨(n - k).toNat, by omega⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have := slope_mono hc (show k ≤ k + j by omega)
      have ih' := ih (by omega)
      push_cast at *
      rw [show k + ((j : ℤ) + 1) = k + j + 1 by ring]
      nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = k - j := ⟨(k - n).toNat, by omega⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have := slope_mono hc (show k - j - 1 ≤ k by omega)
      have ih' := ih (by omega)
      rw [show k - j - 1 + 1 = k - j by ring] at this
      push_cast at *
      rw [show k - ((j : ℤ) + 1) = k - j - 1 by ring]
      nlinarith

lemma dconvex_reflect {h : ℤ → ℝ} (hc : DConvex h) (z : ℤ) : DConvex (fun n => h (z - n)) := by
  intro n
  have := hc (z - n - 2)
  rw [show z - n - 2 + 1 = z - (n + 1) by ring, show z - n - 2 + 2 = z - n by ring] at this
  simp only
  rw [show z - (n + 2) = z - n - 2 by ring]
  linarith

/-- the fractional cost of one term is at least its supporting-line value -/
lemma lp_term_bound {α : Type*} (P : Finset α) (w : α → ℝ) (n : α → ℤ) {h : ℤ → ℝ}
    (hc : DConvex h) (k : ℤ) (hw0 : ∀ p ∈ P, 0 ≤ w p) (hw1 : ∑ p ∈ P, w p = 1) :
    h k + (h (k + 1) - h k) * (∑ p ∈ P, w p * n p - k) ≤ ∑ p ∈ P, w p * h (n p) := by
  calc h k + (h (k + 1) - h k) * (∑ p ∈ P, w p * n p - k)
      = ∑ p ∈ P, w p * (h k + (h (k + 1) - h k) * ((n p : ℝ) - k)) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, mul_sub,
          Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        refine congrArg₂ _ (Finset.sum_congr rfl fun p _ => by ring) (by ring)
    _ ≤ ∑ p ∈ P, w p * h (n p) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (support_line hc k (n p)) (hw0 p hp)

/-! ## The two-mine statement -/

variable {ι : Type*}

/-- a cost term `h (Y a - Y b)` -/
structure CT (ι : Type*) where
  a : Option ι
  b : Option ι
  h : ℤ → ℝ
  conv : DConvex h

def costOf {n : ℕ} (T : Fin n → CT ι) (Y : ι → ℤ) : ℝ :=
  ∑ j, (T j).h (zext Y (T j).a - zext Y (T j).b)

lemma zext_wsum {α : Type*} (P : Finset α) (w : α → ℝ) (Y : α → ι → ℤ) (o : Option ι) :
    zext (∑ p ∈ P, w p • emb (Y p)) o = ∑ p ∈ P, w p * ((zext (Y p) o : ℤ) : ℝ) := by
  cases o <;> simp [zext, emb, Finset.sum_apply]

lemma wsum_bounds {α : Type*} (P : Finset α) (w : α → ℝ) (v : α → ℝ) (lo hi : ℝ)
    (hw0 : ∀ p ∈ P, 0 ≤ w p) (hw1 : ∑ p ∈ P, w p = 1) (hv : ∀ p ∈ P, lo ≤ v p ∧ v p ≤ hi) :
    lo ≤ ∑ p ∈ P, w p * v p ∧ ∑ p ∈ P, w p * v p ≤ hi := by
  constructor
  · calc lo = ∑ p ∈ P, w p * lo := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hv p hp).1 (hw0 p hp)
  · calc ∑ p ∈ P, w p * v p ≤ ∑ p ∈ P, w p * hi :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hv p hp).2 (hw0 p hp)
      _ = hi := by rw [← Finset.sum_mul, hw1, one_mul]

lemma int_mem_of_near {lo hi : ℤ} {r : ℝ} {n : ℤ} (h1 : (lo : ℝ) ≤ r) (h2 : r ≤ hi)
    (h3 : r - 1 < n) (h4 : (n : ℝ) < r + 1) : lo ≤ n ∧ n ≤ hi := by
  have e1 : ((lo - 1 : ℤ) : ℝ) < n := by push_cast; linarith
  have e2 : (n : ℝ) < ((hi + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.mp e1
  have := Int.cast_lt.mp e2
  omega

/-- **Lemma 1 (zero-gap part).** -/
theorem zero_gap_two {n₁ n₂ : ℕ} (C₁ C₂ : List (DC ι)) (T₁ : Fin n₁ → CT ι) (T₂ : Fin n₂ → CT ι)
    (Z : ι → ℤ) (P₁ P₂ : Finset (ι → ℤ)) (w₁ w₂ : (ι → ℤ) → ℝ)
    (hP₁ : ∀ p ∈ P₁, p ∈ X C₁) (hP₂ : ∀ p ∈ P₂, p ∈ X C₂)
    (hw₁0 : ∀ p ∈ P₁, 0 ≤ w₁ p) (hw₁1 : ∑ p ∈ P₁, w₁ p = 1)
    (hw₂0 : ∀ p ∈ P₂, 0 ≤ w₂ p) (hw₂1 : ∑ p ∈ P₂, w₂ p = 1)
    (hsum : ∑ p ∈ P₁, w₁ p • emb p + ∑ p ∈ P₂, w₂ p • emb p = emb Z) :
    ∃ Y₁ ∈ X C₁, ∃ Y₂ ∈ X C₂, Y₁ + Y₂ = Z ∧
      costOf T₁ Y₁ + costOf T₂ Y₂ ≤
        ∑ p ∈ P₁, w₁ p * costOf T₁ p + ∑ p ∈ P₂, w₂ p * costOf T₂ p := by
  set y₁ : ι → ℝ := ∑ p ∈ P₁, w₁ p • emb p with hy₁
  set y₂ : ι → ℝ := ∑ p ∈ P₂, w₂ p • emb p with hy₂
  have zy₁ : ∀ o, zext y₁ o = ∑ p ∈ P₁, w₁ p * ((zext p o : ℤ) : ℝ) := fun o => zext_wsum P₁ w₁ id o
  have zy₂ : ∀ o, zext y₂ o = ∑ p ∈ P₂, w₂ p * ((zext p o : ℤ) : ℝ) := fun o => zext_wsum P₂ w₂ id o
  have zy₂' : ∀ o, zext y₂ o = ((zext Z o : ℤ) : ℝ) - zext y₁ o := by
    intro o
    have : y₂ = emb Z - y₁ := by rw [← hsum]; abel
    rw [this]; cases o <;> simp [zext, emb]
  -- differences of the fractional points lie in the constraint intervals
  have dy₁ : ∀ a b, zext y₁ a - zext y₁ b = ∑ p ∈ P₁, w₁ p * ((zext p a - zext p b : ℤ) : ℝ) := by
    intro a b; rw [zy₁, zy₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  have dy₂ : ∀ a b, zext y₂ a - zext y₂ b = ∑ p ∈ P₂, w₂ p * ((zext p a - zext p b : ℤ) : ℝ) := by
    intro a b; rw [zy₂, zy₂, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  have in₁ : ∀ c ∈ C₁, (c.lo : ℝ) ≤ zext y₁ c.a - zext y₁ c.b ∧ zext y₁ c.a - zext y₁ c.b ≤ c.hi := by
    intro c hc; rw [dy₁]
    exact wsum_bounds P₁ w₁ _ _ _ hw₁0 hw₁1 fun p hp => by
      obtain ⟨h1, h2⟩ := hP₁ p hp c hc
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have in₂ : ∀ c ∈ C₂, (c.lo : ℝ) ≤ zext y₂ c.a - zext y₂ c.b ∧ zext y₂ c.a - zext y₂ c.b ≤ c.hi := by
    intro c hc; rw [dy₂]
    exact wsum_bounds P₂ w₂ _ _ _ hw₂0 hw₂1 fun p hp => by
      obtain ⟨h1, h2⟩ := hP₂ p hp c hc
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- the rounded solution
  set D : Option ι → Option ι → ℝ → ℤ :=
    fun a b θ => ⌊zext y₁ a + θ⌋ - ⌊zext y₁ b + θ⌋ with hD
  set Y₁ : ℝ → ι → ℤ := fun θ i => ⌊y₁ i + θ⌋ - ⌊θ⌋ with hY₁
  set Y₂ : ℝ → ι → ℤ := fun θ => Z - Y₁ θ with hY₂
  have zY₁ : ∀ θ o, zext (Y₁ θ) o = ⌊zext y₁ o + θ⌋ - ⌊θ⌋ := by
    intro θ o; cases o <;> simp [zext, hY₁]
  have dY₁ : ∀ θ a b, zext (Y₁ θ) a - zext (Y₁ θ) b = D a b θ := by
    intro θ a b; rw [zY₁, zY₁]; simp only [hD]; ring
  have dY₂ : ∀ θ a b, zext (Y₂ θ) a - zext (Y₂ θ) b = (zext Z a - zext Z b) - D a b θ := by
    intro θ a b
    have : ∀ o, zext (Y₂ θ) o = zext Z o - zext (Y₁ θ) o := by
      intro o; cases o <;> simp [zext, hY₂]
    rw [this, this, ← dY₁]; ring
  have mem₁ : ∀ θ, Y₁ θ ∈ X C₁ := by
    intro θ c hc
    obtain ⟨h1, h2⟩ := in₁ c hc
    obtain ⟨b1, b2⟩ := floor_shift_diff_bounds (zext y₁ c.a) (zext y₁ c.b) θ
    simp only [DC.satZ, dY₁]
    exact int_mem_of_near h1 h2 b1 b2
  have mem₂ : ∀ θ, Y₂ θ ∈ X C₂ := by
    intro θ c hc
    obtain ⟨h1, h2⟩ := in₂ c hc
    obtain ⟨b1, b2⟩ := floor_shift_diff_bounds (zext y₁ c.a) (zext y₁ c.b) θ
    simp only [DC.satZ, dY₂, hD]
    rw [zy₂', zy₂'] at h1 h2
    refine int_mem_of_near
      (r := ((zext Z c.a : ℤ) : ℝ) - zext Z c.b - (zext y₁ c.a - zext y₁ c.b)) ?_ ?_ ?_ ?_ <;>
      push_cast at b1 b2 h1 h2 ⊢ <;> linarith
  -- cost as a function of θ, term by term
  set f₁ : Fin n₁ → ℝ → ℝ := fun j θ => (T₁ j).h (D (T₁ j).a (T₁ j).b θ) with hf₁
  set f₂ : Fin n₂ → ℝ → ℝ := fun j θ =>
    (fun n => (T₂ j).h ((zext Z (T₂ j).a - zext Z (T₂ j).b) - n)) (D (T₂ j).a (T₂ j).b θ) with hf₂
  have hcostθ : ∀ θ, costOf T₁ (Y₁ θ) + costOf T₂ (Y₂ θ) = ∑ j, f₁ j θ + ∑ j, f₂ j θ := by
    intro θ; simp only [costOf, dY₁, dY₂, hf₁, hf₂]
  have int₁ := fun j => term_integral (zext y₁ (T₁ j).a) (zext y₁ (T₁ j).b) (T₁ j).h
  have int₂ := fun j => term_integral (zext y₁ (T₂ j).a) (zext y₁ (T₂ j).b)
    (fun n => (T₂ j).h ((zext Z (T₂ j).a - zext Z (T₂ j).b) - n))
  have hint : Integrable (fun θ => ∑ j, f₁ j θ + ∑ j, f₂ j θ) μu :=
    (integrable_finsetSum _ fun j _ => (int₁ j).1).add
      (integrable_finsetSum _ fun j _ => (int₂ j).1)
  obtain ⟨θ, hθ⟩ := exists_le_integral hint
  refine ⟨Y₁ θ, mem₁ θ, Y₂ θ, mem₂ θ, by simp [hY₂], ?_⟩
  rw [hcostθ]
  refine hθ.trans ?_
  rw [integral_add (integrable_finsetSum _ fun j _ => (int₁ j).1)
      (integrable_finsetSum _ fun j _ => (int₂ j).1),
    integral_finsetSum _ fun j _ => (int₁ j).1, integral_finsetSum _ fun j _ => (int₂ j).1]
  refine le_of_eq_of_le (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => (int₁ j).2)
    (Finset.sum_congr rfl fun j _ => (int₂ j).2)) ?_
  -- compare with the fractional cost, term by term
  have lp₁ : ∑ p ∈ P₁, w₁ p * costOf T₁ p = ∑ j, ∑ p ∈ P₁, w₁ p *
      (T₁ j).h (zext p (T₁ j).a - zext p (T₁ j).b) := by
    simp only [costOf, Finset.mul_sum]; rw [Finset.sum_comm]
  have lp₂ : ∑ p ∈ P₂, w₂ p * costOf T₂ p = ∑ j, ∑ p ∈ P₂, w₂ p *
      (T₂ j).h (zext p (T₂ j).a - zext p (T₂ j).b) := by
    simp only [costOf, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [lp₁, lp₂]
  apply add_le_add
  · apply Finset.sum_le_sum; intro j _
    have := lp_term_bound P₁ w₁ (fun p => zext p (T₁ j).a - zext p (T₁ j).b) (T₁ j).conv
      ⌊zext y₁ (T₁ j).a - zext y₁ (T₁ j).b⌋ hw₁0 hw₁1
    rw [← dy₁] at this
    exact this
  · apply Finset.sum_le_sum; intro j _
    set zab := zext Z (T₂ j).a - zext Z (T₂ j).b
    have := lp_term_bound P₂ w₂ (fun p => zab - (zext p (T₂ j).a - zext p (T₂ j).b))
      (dconvex_reflect (T₂ j).conv zab) ⌊zext y₁ (T₂ j).a - zext y₁ (T₂ j).b⌋ hw₂0 hw₂1
    have hmean : ∑ p ∈ P₂, w₂ p * (((zab - (zext p (T₂ j).a - zext p (T₂ j).b)) : ℤ) : ℝ) =
        zext y₁ (T₂ j).a - zext y₁ (T₂ j).b := by
      have e := dy₂ (T₂ j).a (T₂ j).b
      rw [zy₂', zy₂'] at e
      have : ∑ p ∈ P₂, w₂ p * (((zab - (zext p (T₂ j).a - zext p (T₂ j).b)) : ℤ) : ℝ) =
          (zab : ℝ) - ∑ p ∈ P₂, w₂ p * ((zext p (T₂ j).a - zext p (T₂ j).b : ℤ) : ℝ) := by
        push_cast
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₂1, one_mul]
      rw [this, ← e]; simp only [zab]; push_cast; ring
    rw [hmean] at this
    simpa [sub_sub_cancel] using this

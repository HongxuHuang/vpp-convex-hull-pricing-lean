import Paper3lean.Theorem1

/-!
# Theorems 1 and 2 under a tolerance band

Power pricing (P) couples the mines by a band `lo ≤ ∑ᵢ xᵢ ≤ hi` instead of an equality.
We add a zero-cost *slack agent* whose plans are the integer points `s` of the box
`[-hi, -lo]`, so that the band becomes the equality `∑ᵢ xᵢ + s = 0`.

* `box_hull`: every real point of an integer box is a convex combination of the box's integer
  points (round one non-integer coordinate up or down and induct). Hence every fractional
  band solution extends to a fractional solution of the slack-augmented equality problem with
  the same value.
* `box_comb`: conversely, any convex combination of box points stays in the box, so the
  slack-augmented master is no better than the band master.
* `uplift_bound_band` (**Theorem 1, band form**): the unconditional bound holds with `R`
  enlarged to cover the band width. The slack agent has zero cost range, so `D` is unchanged.
* `uplift_bound_idp_band` (**Theorem 2, band form**): if the slack-augmented family has IDP,
  the bound `m · D` holds.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset Classical

namespace Band

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- integer points of a box -/
def box (lo hi : Fin m → ℤ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset (fun j => Finset.Icc (lo j) (hi j))

lemma mem_box {lo hi z : Fin m → ℤ} : z ∈ box lo hi ↔ ∀ j, lo j ≤ z j ∧ z j ≤ hi j := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

/-- non-integer coordinates of a real point -/
def nonint (y : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun j => ((⌊y j⌋ : ℤ) : ℝ) ≠ y j)

def InBand (lo hi : Fin m → ℤ) (y : Fin m → ℝ) : Prop := ∀ j, (lo j : ℝ) ≤ y j ∧ y j ≤ hi j

lemma box_hull_int (lo hi : Fin m → ℤ) (y : Fin m → ℝ) (h0 : nonint y = ∅)
    (hy : InBand lo hi y) :
    ∃ μ : (Fin m → ℤ) → ℝ, (∀ z ∈ box lo hi, 0 ≤ μ z) ∧ ∑ z ∈ box lo hi, μ z = 1 ∧
      ∑ z ∈ box lo hi, μ z • toR z = y := by
  have hint : ∀ j, ((⌊y j⌋ : ℤ) : ℝ) = y j := by
    intro j; by_contra h
    have : j ∈ nonint y := by simp [nonint, h]
    rw [h0] at this; simp at this
  obtain ⟨z0, hz0def⟩ : ∃ z0 : Fin m → ℤ, z0 = fun j => ⌊y j⌋ := ⟨_, rfl⟩
  have hz0 : z0 ∈ box lo hi := by
    rw [mem_box]; intro j
    subst hz0def
    refine ⟨Int.le_floor.mpr (hy j).1, ?_⟩
    have : ((⌊y j⌋ : ℤ) : ℝ) ≤ hi j := by rw [hint j]; exact (hy j).2
    exact_mod_cast this
  refine ⟨fun z => if z = z0 then 1 else 0, fun z _ => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', hz0]
  · simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']; simp only [hz0, ite_true]
    funext j; simp [toR, hz0def, hint j]

/-- Every real point of an integer box is a convex combination of its integer points. -/
lemma box_hull (lo hi : Fin m → ℤ) : ∀ (n : ℕ) (y : Fin m → ℝ), (nonint y).card ≤ n →
    InBand lo hi y →
    ∃ μ : (Fin m → ℤ) → ℝ, (∀ z ∈ box lo hi, 0 ≤ μ z) ∧ ∑ z ∈ box lo hi, μ z = 1 ∧
      ∑ z ∈ box lo hi, μ z • toR z = y := by
  intro n
  induction n with
  | zero =>
    intro y hn hy
    exact box_hull_int lo hi y (Finset.card_eq_zero.mp (by omega)) hy
  | succ n ih =>
    intro y hn hy
    by_cases h0 : nonint y = ∅
    · exact box_hull_int lo hi y h0 hy
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp h0
    have hjne : ((⌊y j⌋ : ℤ) : ℝ) ≠ y j := (Finset.mem_filter.mp hj).2
    have hyhi : y j < hi j := by
      rcases lt_or_eq_of_le (hy j).2 with h | h
      · exact h
      · exfalso; apply hjne; rw [h]; simp
    obtain ⟨f, hf⟩ : ∃ f : ℤ, f = ⌊y j⌋ := ⟨_, rfl⟩
    have hfl : (f : ℝ) ≤ y j := by rw [hf]; exact Int.floor_le _
    have hlt : y j < f + 1 := by rw [hf]; exact Int.lt_floor_add_one _
    have hlo : lo j ≤ f := by rw [hf]; exact Int.le_floor.mpr (hy j).1
    have hhi : f + 1 ≤ hi j := by
      have := Int.floor_lt.mpr hyhi; rw [← hf] at this; omega
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = y j - f := ⟨_, rfl⟩
    have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
    have hθ1 : 1 - θ ≥ 0 := by rw [hθ]; linarith
    -- reducing the number of non-integer coordinates
    have hsub : ∀ y' : Fin m → ℝ, (∀ k, k ≠ j → y' k = y k) → (∃ g : ℤ, y' j = g) →
        (nonint y').card ≤ n := by
      rintro y' hk ⟨g, hg⟩
      have hs : nonint y' ⊆ (nonint y).erase j := by
        intro k hk'
        simp only [nonint, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        by_cases hkj : k = j
        · rw [hkj, hg] at hk'; simp at hk'
        · rw [Finset.mem_erase]; refine ⟨hkj, ?_⟩
          simp only [nonint, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hk k hkj] at hk'
      have h1 := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem hj] at h1; omega
    obtain ⟨yd, hyd⟩ : ∃ yd : Fin m → ℝ, yd = fun k => if k = j then (f : ℝ) else y k := ⟨_, rfl⟩
    obtain ⟨yu, hyu⟩ : ∃ yu : Fin m → ℝ, yu = fun k => if k = j then (f : ℝ) + 1 else y k :=
      ⟨_, rfl⟩
    have hbd : InBand lo hi yd := by
      intro k; by_cases hk : k = j
      · rw [hyd]; simp only [hk, ite_true]
        have h2 : ((f + 1 : ℤ) : ℝ) ≤ hi j := by exact_mod_cast hhi
        push_cast at h2
        exact ⟨by exact_mod_cast hlo, by linarith⟩
      · rw [hyd]; simp only [hk, ite_false]; exact hy k
    have hbu : InBand lo hi yu := by
      intro k; by_cases hk : k = j
      · rw [hyu]; simp only [hk, ite_true]
        have h2 : ((f + 1 : ℤ) : ℝ) ≤ hi j := by exact_mod_cast hhi
        have h3 : (lo j : ℝ) ≤ f := by exact_mod_cast hlo
        push_cast at h2
        exact ⟨by linarith, h2⟩
      · rw [hyu]; simp only [hk, ite_false]; exact hy k
    obtain ⟨μd, hμd0, hμd1, hμdy⟩ := ih yd
      (hsub yd (fun k hk => by rw [hyd]; simp [hk]) ⟨f, by rw [hyd]; simp⟩) hbd
    obtain ⟨μu, hμu0, hμu1, hμuy⟩ := ih yu
      (hsub yu (fun k hk => by rw [hyu]; simp [hk]) ⟨f + 1, by rw [hyu]; simp⟩) hbu
    refine ⟨fun z => θ * μu z + (1 - θ) * μd z, fun z hz =>
      add_nonneg (mul_nonneg hθ0 (hμu0 z hz)) (mul_nonneg hθ1 (hμd0 z hz)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμu1, hμd1]; ring
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hμuy, hμdy]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyu, hyd]
      by_cases hk : k = j
      · simp only [hk, ite_true]; rw [hθ]; ring
      · simp only [hk, ite_false]; ring

/-- Convex combinations of box points stay in the box. -/
lemma box_comb (lo hi : Fin m → ℤ) (μ : (Fin m → ℤ) → ℝ) (h0 : ∀ z ∈ box lo hi, 0 ≤ μ z)
    (h1 : ∑ z ∈ box lo hi, μ z = 1) : InBand lo hi (∑ z ∈ box lo hi, μ z • toR z) := by
  intro j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, toR]
  constructor
  · calc (lo j : ℝ) = ∑ z ∈ box lo hi, μ z * lo j := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast ((mem_box.mp hz) j).1) (h0 z hz)
  · calc _ ≤ ∑ z ∈ box lo hi, μ z * hi j := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast ((mem_box.mp hz) j).2) (h0 z hz)
      _ = hi j := by rw [← Finset.sum_mul, h1, one_mul]

variable (X : ι → Finset (Fin m → ℤ))

/-- plan sets with the slack agent `none`, whose plans are the integer points of `[-hi, -lo]` -/
def Xb (lo hi : Fin m → ℤ) : Option ι → Finset (Fin m → ℤ)
  | none => box (-hi) (-lo)
  | some i => X i

/-- costs with the zero-cost slack agent -/
def cb (c : ι → (Fin m → ℤ) → ℝ) : Option ι → (Fin m → ℤ) → ℝ
  | none => fun _ => 0
  | some i => c i

lemma agg_b (lo hi : Fin m → ℤ) (v : Option ι → (Fin m → ℤ) → ℝ) :
    agg (Xb X lo hi) v =
      (∑ z ∈ box (-hi) (-lo), v none z • toR z) + agg X (fun i => v (some i)) := by
  simp only [agg, Fintype.sum_option, Xb]

lemma mval_b (lo hi : Fin m → ℤ) (c : ι → (Fin m → ℤ) → ℝ) (v : Option ι → (Fin m → ℤ) → ℝ) :
    mval (Xb X lo hi) (cb c) v = mval X c (fun i => v (some i)) := by
  simp [mval, Fintype.sum_option, Xb, cb]

lemma valid_b (lo hi : Fin m → ℤ) (v : Option ι → (Fin m → ℤ) → ℝ) :
    Valid (Xb X lo hi) v ↔ ((∀ z ∈ box (-hi) (-lo), 0 ≤ v none z) ∧
      ∑ z ∈ box (-hi) (-lo), v none z = 1) ∧ Valid X (fun i => v (some i)) := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0 none, h1 none⟩, fun i => h0 (some i), fun i => h1 (some i)⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    refine ⟨fun o => ?_, fun o => ?_⟩
    · cases o with
      | none => exact h0
      | some i => exact h2 i
    · cases o with
      | none => exact h1
      | some i => exact h3 i

lemma hD_b (lo hi : Fin m → ℤ) (c : ι → (Fin m → ℤ) → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, c i x ≤ c i y + D) :
    ∀ o, ∀ x ∈ Xb X lo hi o, ∀ y ∈ Xb X lo hi o, cb c o x ≤ cb c o y + D := by
  intro o
  cases o with
  | none => intro x _ y _; simp [cb, hD0]
  | some i => exact hD i

/-- A fractional band solution extends, via slack weights, to a fractional equality solution. -/
lemma extend (lo hi : Fin m → ℤ) (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w)
    (hband : InBand lo hi (agg X w)) :
    ∃ v : Option ι → (Fin m → ℤ) → ℝ, Valid (Xb X lo hi) v ∧ agg (Xb X lo hi) v = toR 0 ∧
      (fun i => v (some i)) = w := by
  obtain ⟨μ, hμ0, hμ1, hμy⟩ := box_hull (-hi) (-lo) _ (-agg X w) le_rfl (fun j => by
    have := hband j
    simp only [Pi.neg_apply, Int.cast_neg]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  refine ⟨fun o => o.elim μ w, (valid_b X lo hi _).2 ⟨⟨hμ0, hμ1⟩, hw⟩, ?_, rfl⟩
  rw [agg_b]
  simp only [Option.elim]
  rw [hμy, toR_zero]; simp

/-- Any integer solution of the slack-augmented equality problem gives one inside the band. -/
lemma restrict (lo hi : Fin m → ℤ) (z : Option ι → (Fin m → ℤ)) (hz : ∀ o, z o ∈ Xb X lo hi o)
    (hsum : ∑ o, z o = 0) : InBand lo hi (toR (∑ i, z (some i))) := by
  rw [Fintype.sum_option] at hsum
  have hnone := mem_box.mp (hz none)
  intro j
  have hj := congrFun hsum j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hj
  have h1 := (hnone j).1; have h2 := (hnone j).2
  simp only [Pi.neg_apply] at h1 h2
  simp only [toR, Finset.sum_apply]
  constructor
  · have : lo j ≤ ∑ i, z (some i) j := by linarith
    exact_mod_cast this
  · have : ∑ i, z (some i) j ≤ hi j := by linarith
    exact_mod_cast this

/-- **Theorem 1, band form.** The unconditional bound for a band `lo ≤ ∑ᵢ xᵢ ≤ hi`, with `R`
also covering the band width. -/
theorem uplift_bound_band (c : ι → (Fin m → ℤ) → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, c i x ≤ c i y + D)
    (R : ℕ) (hR : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ∀ j, |x j - y j| ≤ R)
    (lo hi : Fin m → ℤ) (hW : ∀ j, hi j - lo j ≤ R)
    (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w) (hband : InBand lo hi (agg X w))
    (hopt : ∀ w', Valid X w' → InBand lo hi (agg X w') → mval X c w ≤ mval X c w')
    (hfeas : ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ InBand lo hi (toR (∑ i, z i))) :
    ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ InBand lo hi (toR (∑ i, z i)) ∧
      ∑ i, c i (z i) ≤ mval X c w + (m + (2 * m * (m + 2) * R + 1) ^ m) * D := by
  obtain ⟨v, hv, hagg0, hvw⟩ := extend X lo hi w hw hband
  have hR' : ∀ o, ∀ x ∈ Xb X lo hi o, ∀ y ∈ Xb X lo hi o, ∀ j, |x j - y j| ≤ R := by
    intro o
    cases o with
    | none =>
      intro x hx y hy j
      have h1 := (mem_box.mp hx) j; have h2 := (mem_box.mp hy) j; have h3 := hW j
      simp only [Pi.neg_apply] at h1 h2
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | some i => exact hR i
  have hopt' : ∀ w'', Valid (Xb X lo hi) w'' → agg (Xb X lo hi) w'' = agg (Xb X lo hi) v →
      mval (Xb X lo hi) (cb c) v ≤ mval (Xb X lo hi) (cb c) w'' := by
    intro w'' hv'' hagg''
    obtain ⟨⟨h0, h1⟩, hw''⟩ := (valid_b X lo hi w'').1 hv''
    rw [mval_b, mval_b, hvw]
    apply hopt _ hw''
    have hs := box_comb (-hi) (-lo) (w'' none) h0 h1
    rw [hagg0, agg_b] at hagg''
    intro j
    have hj := congrFun hagg'' j
    have hsj := hs j
    simp only [Pi.add_apply, toR_zero, Pi.zero_apply] at hj
    simp only [Pi.neg_apply, Int.cast_neg] at hsj
    constructor <;> linarith [hsj.1, hsj.2]
  have hfeas' : ∃ z : Option ι → (Fin m → ℤ), (∀ o, z o ∈ Xb X lo hi o) ∧ ∑ o, z o = 0 := by
    obtain ⟨z, hzX, hzb⟩ := hfeas
    refine ⟨fun o => o.elim (-(∑ i, z i)) z, fun o => ?_, ?_⟩
    · cases o with
      | none =>
        show -(∑ i, z i) ∈ box (-hi) (-lo)
        rw [mem_box]; intro j
        have := hzb j
        simp only [toR] at this
        have a1 : lo j ≤ (∑ i, z i) j := by exact_mod_cast this.1
        have a2 : (∑ i, z i) j ≤ hi j := by exact_mod_cast this.2
        simp only [Pi.neg_apply]; constructor <;> linarith
      | some i => exact hzX i
    · rw [Fintype.sum_option]; simp
  obtain ⟨z', hz'X, hz'0, hcost⟩ := uplift_bound_unconditional (Xb X lo hi) (cb c) D hD0
    (hD_b X lo hi c D hD0 hD) R hR' v hv 0 hagg0 hopt' hfeas'
  refine ⟨fun i => z' (some i), fun i => hz'X (some i), restrict X lo hi z' hz'X hz'0, ?_⟩
  rw [Fintype.sum_option] at hcost
  rw [mval_b, hvw] at hcost
  simpa [cb] using hcost

/-- **Theorem 2, band form.** If the slack-augmented family has IDP, the bound `m · D` holds
for every fractional band solution. -/
theorem uplift_bound_idp_band (c : ι → (Fin m → ℤ) → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, c i x ≤ c i y + D)
    (lo hi : Fin m → ℤ) (hidp : IDP (Xb X lo hi))
    (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w) (hband : InBand lo hi (agg X w)) :
    ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ InBand lo hi (toR (∑ i, z i)) ∧
      ∑ i, c i (z i) ≤ mval X c w + m * D := by
  obtain ⟨v, hv, hagg0, hvw⟩ := extend X lo hi w hw hband
  obtain ⟨z', hz'X, hz'0, hcost⟩ := uplift_bound_idp (Xb X lo hi) (cb c) D hD0
    (hD_b X lo hi c D hD0 hD) hidp v hv 0 hagg0
  refine ⟨fun i => z' (some i), fun i => hz'X (some i), restrict X lo hi z' hz'X hz'0, ?_⟩
  rw [Fintype.sum_option] at hcost
  rw [mval_b, hvw] at hcost
  simpa [cb] using hcost

end Band

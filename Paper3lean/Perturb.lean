import Mathlib

/-!
# Two shared tools

* `exists_step`: moving along a direction from a nonnegative point, the largest step that keeps
  all coordinates nonnegative makes some coordinate with negative direction exactly zero.
* `exists_relation`: more than `m` vectors in `ℝᵐ` admit a nontrivial linear relation.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset

/-- Ratio test. -/
theorem exists_step {κ : Type*} (S : Finset κ) (a h : κ → ℝ) (ha : ∀ k ∈ S, 0 ≤ a k)
    (hneg : ∃ k ∈ S, h k < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ k ∈ S, 0 ≤ a k + t * h k) ∧ ∃ k ∈ S, h k < 0 ∧ a k + t * h k = 0 := by
  classical
  set N := S.filter (fun k => h k < 0)
  have hN : N.Nonempty := by
    obtain ⟨k, hk, hk'⟩ := hneg; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hk'⟩⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image N (fun k => a k / (-h k)) hN
  obtain ⟨hk0S, hk0n⟩ := Finset.mem_filter.mp hk0
  refine ⟨a k0 / (-h k0), div_nonneg (ha k0 hk0S) (by linarith), ?_, k0, hk0S, hk0n, ?_⟩
  · intro k hk
    by_cases hkn : h k < 0
    · have := hmin k (Finset.mem_filter.mpr ⟨hk, hkn⟩)
      have hpos : 0 < -h k := by linarith
      rw [le_div_iff₀ hpos] at this
      nlinarith
    · push Not at hkn
      have : 0 ≤ a k0 / (-h k0) := div_nonneg (ha k0 hk0S) (by linarith)
      nlinarith [ha k hk]
  · have hk : h k0 ≠ 0 := by linarith
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hk]
    ring

/-- More than `m` vectors in `ℝᵐ` are linearly dependent. -/
theorem exists_relation {ι : Type*} {m : ℕ} (s : Finset ι) (v : ι → (Fin m → ℝ))
    (h : m < s.card) : ∃ f : ι → ℝ, ∑ i ∈ s, f i • v i = 0 ∧ ∃ i ∈ s, f i ≠ 0 := by
  classical
  have hn : ¬ LinearIndepOn ℝ v (s : Set ι) := by
    intro hli
    have := LinearIndependent.fintype_card_le_finrank hli
    simp at this
    omega
  by_contra H
  push Not at H
  apply hn
  rw [linearIndepOn_finset_iff]
  intro f hf i hi
  by_contra hfi
  exact hfi (H f hf i hi)

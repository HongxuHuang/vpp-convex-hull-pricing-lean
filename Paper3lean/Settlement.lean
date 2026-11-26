import Mathlib

/-!
# Properties 1–2: baseline-deviation settlement

Mine `i` has a finite nonempty plan set `X i`, coupling image `G i x ∈ ℝᵐ` and cost `c i x`.
At price `π`:
* `V i π = max_{x ∈ X i} (π ⬝ G i x - c i x)` (best-response surplus),
* uplift `φ i = V i π - (π ⬝ G i x⋆ - c i x⋆)`,
* transfer `T i = π ⬝ (G i x⋆ - G i x⁰) + φ i`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ} {P : ι → Type*}

/-- best-response surplus -/
def V (X : ∀ i, Finset (P i)) (hX : ∀ i, (X i).Nonempty)
    (G : ∀ i, P i → (Fin m → ℝ)) (c : ∀ i, P i → ℝ) (π : Fin m → ℝ) (i : ι) : ℝ :=
  (X i).sup' (hX i) (fun x => π ⬝ᵥ G i x - c i x)

/-- uplift of mine `i` for executing `xs i` -/
def uplift (X : ∀ i, Finset (P i)) (hX : ∀ i, (X i).Nonempty)
    (G : ∀ i, P i → (Fin m → ℝ)) (c : ∀ i, P i → ℝ) (π : Fin m → ℝ) (xs : ∀ i, P i) (i : ι) : ℝ :=
  V X hX G c π i - (π ⬝ᵥ G i (xs i) - c i (xs i))

/-- baseline-deviation transfer -/
def transfer (X : ∀ i, Finset (P i)) (hX : ∀ i, (X i).Nonempty)
    (G : ∀ i, P i → (Fin m → ℝ)) (c : ∀ i, P i → ℝ) (π : Fin m → ℝ) (xs x0 : ∀ i, P i) (i : ι) :
    ℝ :=
  π ⬝ᵥ (G i (xs i) - G i (x0 i)) + uplift X hX G c π xs i

variable (X : ∀ i, Finset (P i)) (hX : ∀ i, (X i).Nonempty)
    (G : ∀ i, P i → (Fin m → ℝ)) (c : ∀ i, P i → ℝ)

/-- Uplift is nonnegative whenever the executed plan is feasible. -/
theorem uplift_nonneg (π : Fin m → ℝ) (xs : ∀ i, P i) (i : ι) (h : xs i ∈ X i) :
    0 ≤ uplift X hX G c π xs i := by
  unfold uplift V
  have := Finset.le_sup' (fun x => π ⬝ᵥ G i x - c i x) h
  linarith

/-- **Property 1 (individual rationality).** For every price, the transfer covers the true
tracking cost `c(x⋆) - c(x⁰)`, provided the baseline is feasible. -/
theorem individual_rationality (π : Fin m → ℝ) (xs x0 : ∀ i, P i) (i : ι) (h0 : x0 i ∈ X i) :
    c i (xs i) - c i (x0 i) ≤ transfer X hX G c π xs x0 i := by
  unfold transfer uplift V
  have := Finset.le_sup' (fun x => π ⬝ᵥ G i x - c i x) h0
  simp only [dotProduct_sub] at *
  linarith

/-- **Property 2 (spending decomposition).** Let `b̂` attain `min_{b ∈ 𝓑} π ⬝ b`, so that
`L(π) = π ⬝ b̂ - ∑ V`. If `π` is a convex hull price, `L(π) = Z_LD`, then total spending equals
`π ⬝ (b̂ - b₀) + (Z_IP - Z_LD)`, where `b₀ = ∑ G x⁰` and `Z_IP = ∑ c(x⋆)`. -/
theorem spending_decomposition (π bhat : Fin m → ℝ) (xs x0 : ∀ i, P i) (ZLD : ℝ)
    (hL : π ⬝ᵥ bhat - ∑ i, V X hX G c π i = ZLD) :
    ∑ i, transfer X hX G c π xs x0 i =
      π ⬝ᵥ (bhat - ∑ i, G i (x0 i)) + (∑ i, c i (xs i) - ZLD) := by
  unfold transfer uplift
  simp only [dotProduct_sub, dotProduct_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at *
  linarith

/-- Total uplift under a band: with `b = ∑ G x⋆` the executed aggregate,
`∑ φ = (Z_IP - Z_LD) - π ⬝ (b - b̂)`, and `π ⬝ (b - b̂) ≥ 0` when `b̂` minimizes `π ⬝ ·` over a
set containing `b`. Hence band uplift never exceeds `Z_IP - Z_LD`. -/
theorem total_uplift_band (π bhat : Fin m → ℝ) (xs : ∀ i, P i) (ZLD : ℝ)
    (hL : π ⬝ᵥ bhat - ∑ i, V X hX G c π i = ZLD)
    (hmin : π ⬝ᵥ bhat ≤ π ⬝ᵥ ∑ i, G i (xs i)) :
    ∑ i, uplift X hX G c π xs i ≤ ∑ i, c i (xs i) - ZLD := by
  unfold uplift
  simp only [dotProduct_sum, Finset.sum_sub_distrib] at *
  linarith

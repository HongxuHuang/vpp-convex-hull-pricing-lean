import Paper3lean.Settlement

/-!
# Price embedding: stage prices weakly dominate power prices

A power price `q` (one entry per period) induces a stage price `π` (one entry per stage-period)
through `π_{s,t} = g_s q_t`. Because unit powers `g_s` are common to all mines, the stage
coupling image and the power coupling image of every plan are then related by
`π ⬝ G^S x = q ⬝ G^P x - k_i`, with a constant `k_i = q ⬝ p^fix_i` per mine.

Consequences, for the same executed schedule `x⋆`:
* each mine's uplift and each mine's transfer are the same under `(π, S)` and `(q, P)`;
* the stage Lagrangian at `π` is at least the power Lagrangian at `q` (band coupling), hence
  `Z_LD^S ≥ Z_LD^P`;
* the total stage uplift at any price that is at least as good in the stage dual is at most the
  total power uplift at `q`; in particular a power price supporting `x⋆` yields a supporting
  stage price.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset

namespace Embed

variable {ι : Type*} [Fintype ι] {P : ι → Type*} {m T : ℕ}
variable (X : ∀ i, Finset (P i)) (hX : ∀ i, (X i).Nonempty) (c : ∀ i, P i → ℝ)
variable (GP : ∀ i, P i → (Fin T → ℝ)) (GS : ∀ i, P i → (Fin m → ℝ))
variable (q : Fin T → ℝ) (π : Fin m → ℝ) (k : ι → ℝ)

/-- Best-response surplus under the embedded price differs by the constant `k i`. -/
theorem V_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (i : ι) :
    V X hX GS c π i = V X hX GP c q i - k i := by
  unfold V
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    have h := Finset.le_sup' (fun x => q ⬝ᵥ GP i x - c i x) hx
    rw [hE]
    linarith
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' (hX i) (fun x => q ⬝ᵥ GP i x - c i x)
    rw [hmax]
    have h := Finset.le_sup' (fun x => π ⬝ᵥ GS i x - c i x) hx
    rw [hE] at h
    linarith

/-- Each mine's uplift is the same under the embedded stage price. -/
theorem uplift_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (xs : ∀ i, P i) (i : ι) :
    uplift X hX GS c π xs i = uplift X hX GP c q xs i := by
  unfold uplift
  rw [V_embed X hX c GP GS q π k hE, hE]
  ring

/-- Each mine's baseline-deviation transfer is the same under the embedded stage price. -/
theorem transfer_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (xs x0 : ∀ i, P i)
    (i : ι) : transfer X hX GS c π xs x0 i = transfer X hX GP c q xs x0 i := by
  unfold transfer
  rw [uplift_embed X hX c GP GS q π k hE, dotProduct_sub, dotProduct_sub, hE, hE]
  ring

/-- The stage Lagrangian at the embedded price is at least the power Lagrangian at `q`.
Power coupling is a band: `bhat` minimizes `q ⬝ ·` over a set containing the executed aggregate.
Stage coupling is the equality `∑ G^S x = ∑ G^S x⋆`. -/
theorem L_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (xs : ∀ i, P i)
    (bhat : Fin T → ℝ) (hmin : q ⬝ᵥ bhat ≤ q ⬝ᵥ ∑ i, GP i (xs i)) :
    q ⬝ᵥ bhat - ∑ i, V X hX GP c q i ≤
      π ⬝ᵥ ∑ i, GS i (xs i) - ∑ i, V X hX GS c π i := by
  rw [dotProduct_sum] at hmin ⊢
  simp only [hE, V_embed X hX c GP GS q π k hE, Finset.sum_sub_distrib]
  linarith

/-- Total stage uplift at any stage price `π'` that is at least as good as the embedded price in
the stage dual (e.g. a stage convex hull price) is at most the total power uplift at `q`. -/
theorem total_uplift_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (xs : ∀ i, P i)
    (π' : Fin m → ℝ)
    (hbetter : π ⬝ᵥ ∑ i, GS i (xs i) - ∑ i, V X hX GS c π i ≤
      π' ⬝ᵥ ∑ i, GS i (xs i) - ∑ i, V X hX GS c π' i) :
    ∑ i, uplift X hX GS c π' xs i ≤ ∑ i, uplift X hX GP c q xs i := by
  have h : ∀ i, uplift X hX GS c π xs i = uplift X hX GP c q xs i :=
    uplift_embed X hX c GP GS q π k hE xs
  rw [← Finset.sum_congr rfl (fun i _ => h i)]
  unfold uplift
  simp only [dotProduct_sum, Finset.sum_sub_distrib] at hbetter ⊢
  linarith

/-- If a power price supports `x⋆` (zero uplift for every mine), so does the embedded stage price. -/
theorem support_embed (hE : ∀ i x, π ⬝ᵥ GS i x = q ⬝ᵥ GP i x - k i) (xs : ∀ i, P i)
    (h0 : ∀ i, uplift X hX GP c q xs i = 0) (i : ι) : uplift X hX GS c π xs i = 0 := by
  rw [uplift_embed X hX c GP GS q π k hE, h0]

/-- **The embedding hypothesis holds for `π_r = g_r q_{t(r)}`.** Stage-period commodity `r` has
period `per r` and unit power `g r` (common to all mines); the power of mine `i` in period `t` is
`∑_{r : per r = t} g r · u_r + p^fix_t`. -/
theorem embed_holds (per : Fin m → Fin T) (g : Fin m → ℝ) (pfix : ι → Fin T → ℝ)
    (hGP : ∀ i x t, GP i x t = (∑ r ∈ univ.filter (fun r => per r = t), g r * GS i x r) + pfix i t)
    (i : ι) (x : P i) :
    (fun r => g r * q (per r)) ⬝ᵥ GS i x = q ⬝ᵥ GP i x - q ⬝ᵥ pfix i := by
  have hp : GP i x = (fun t => ∑ r ∈ univ.filter (fun r => per r = t), g r * GS i x r) + pfix i := by
    funext t; simp [hGP]
  rw [hp, dotProduct_add]
  simp only [dotProduct, Finset.mul_sum, add_sub_cancel_right]
  rw [← Finset.sum_fiberwise univ per (fun r => g r * q (per r) * GS i x r)]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]
  ring

end Embed

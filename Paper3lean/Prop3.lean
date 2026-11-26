import Mathlib

noncomputable section
open scoped Pointwise

/-!
# Proposition 3: integer decomposition fails for three mines (S = 3 stages, T = 3 periods)

A plan `u s t` is the number of running units of stage `s` in period `t`.  Bin `s` (between
stages `s` and `s+1`) has level `L0 + cum u s t - cum u (s+1) t ∈ [0, cap]`.

* Mine A: 1 unit per stage, each stage runs once (Q = 1), bins capacity 1, initially empty.
* Mine B: same, bins initially full.
* Mine C: 1 unit per stage, each stage runs twice (Q = 2), bins capacity 2, initial level 1.

The stage-by-period target `(1,2,1), (2,0,2), (1,2,1)` lies in `conv X_A + conv X_B + conv X_C`
but is not a sum of integer plans.
-/

abbrev Plan := Fin 3 → Fin 3 → ℤ

structure Mine where
  n : ℤ
  Q : ℤ
  cap : ℤ
  L0 : ℤ

/-- cumulative running units of stage `s` up to and including period `t` -/
def cum (u : Plan) (s : Fin 3) : Fin 3 → ℤ
  | 0 => u s 0
  | 1 => u s 0 + u s 1
  | 2 => u s 0 + u s 1 + u s 2

def bin (m : Mine) (u : Plan) (s : Fin 2) (t : Fin 3) : ℤ :=
  m.L0 + cum u s.castSucc t - cum u s.succ t

def feas (m : Mine) (u : Plan) : Prop :=
  (∀ s t, 0 ≤ u s t ∧ u s t ≤ m.n) ∧
  (∀ s, u s 0 + u s 1 + u s 2 = m.Q) ∧
  (∀ s t, 0 ≤ bin m u s t ∧ bin m u s t ≤ m.cap)

instance (m : Mine) (u : Plan) : Decidable (feas m u) := by
  unfold feas; infer_instance

def mA : Mine := ⟨1, 1, 1, 0⟩
def mB : Mine := ⟨1, 1, 1, 1⟩
def mC : Mine := ⟨1, 2, 2, 1⟩

def target : Plan := ![![1, 2, 1], ![2, 0, 2], ![1, 2, 1]]

/-! ## The target is not a sum of integer plans -/

theorem no_integer_decomposition :
    ¬ ∃ a b c : Plan, feas mA a ∧ feas mB b ∧ feas mC c ∧
      ∀ s t, a s t + b s t + c s t = target s t := by
  rintro ⟨a, b, c, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, hs⟩
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff] at *
  simp [bin, cum, mA, mB, mC, target, Fin.succ, Fin.castSucc] at *
  -- hand proof: split on whether mine A runs stage 2 in period 1; each branch is LP-infeasible
  casesm* _ ∧ _
  rcases le_or_gt (a 1 0) 0 with h | h <;> linarith

/-! ## The target lies in the sum of the convex hulls -/

def embR (u : Plan) : Fin 3 → Fin 3 → ℝ := fun s t => (u s t : ℝ)

def XR (m : Mine) : Set (Fin 3 → Fin 3 → ℝ) := embR '' {u | feas m u}

def A1 : Plan := ![![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]
def A2 : Plan := ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0]]
def B1 : Plan := ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0]]
def B2 : Plan := ![![0, 1, 0], ![1, 0, 0], ![1, 0, 0]]
def C1 : Plan := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
def C2 : Plan := ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

lemma mid_mem {S : Set (Fin 3 → Fin 3 → ℝ)} {x y} (hx : x ∈ S) (hy : y ∈ S) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ convexHull ℝ S :=
  convex_convexHull ℝ S (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hy)
    (by norm_num) (by norm_num) (by norm_num)

lemma memX {m : Mine} {u : Plan} (h : feas m u) : embR u ∈ XR m := ⟨u, h, rfl⟩

theorem target_in_hull_sum :
    embR target ∈ convexHull ℝ (XR mA) + convexHull ℝ (XR mB) + convexHull ℝ (XR mC) := by
  have hA := mid_mem (memX (m := mA) (u := A1) (by decide)) (memX (m := mA) (u := A2) (by decide))
  have hB := mid_mem (memX (m := mB) (u := B1) (by decide)) (memX (m := mB) (u := B2) (by decide))
  have hC := mid_mem (memX (m := mC) (u := C1) (by decide)) (memX (m := mC) (u := C2) (by decide))
  convert Set.add_mem_add (Set.add_mem_add hA hB) hC using 1
  funext s t
  fin_cases s <;> fin_cases t <;>
    simp [embR, target, A1, A2, B1, B2, C1, C2] <;> norm_num

/-- **Proposition 3.** Integer decomposition fails for three mines under stage pricing. -/
theorem idp_fails_three_mines :
    (embR target ∈ convexHull ℝ (XR mA) + convexHull ℝ (XR mB) + convexHull ℝ (XR mC)) ∧
    ¬ ∃ a b c : Plan, feas mA a ∧ feas mB b ∧ feas mC c ∧
      ∀ s t, a s t + b s t + c s t = target s t :=
  ⟨target_in_hull_sum, no_integer_decomposition⟩

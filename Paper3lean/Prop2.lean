import Mathlib

noncomputable section

/-!
# Proposition 2: series stages break aggregate-power pricing (T = 2, two mines)

Data (from enumerating mine 1's stage plans): mine 1 can produce the power profiles
(0,2), (1,1), (2,0) at minimum costs 0.607, 1.086, 1.521; mine 2 can only produce (2,2) at cost 0.
Target (3,3).  A linear-price equilibrium is a price `q` and profiles summing to the target such
that every mine's profile minimizes cost + q·p over its own feasible profiles.
-/

abbrev Prof := ℤ × ℤ

def S1 : List Prof := [(0, 2), (1, 1), (2, 0)]
def S2 : List Prof := [(2, 2)]

def F1 : Prof → ℝ
  | (0, 2) => 607 / 1000
  | (1, 1) => 1086 / 1000
  | (2, 0) => 1521 / 1000
  | _ => 0

def F2 : Prof → ℝ := fun _ => 0

def pay (q : ℝ × ℝ) (p : Prof) : ℝ := q.1 * p.1 + q.2 * p.2

def IsEq (q : ℝ × ℝ) (p1 p2 : Prof) : Prop :=
  p1 ∈ S1 ∧ p2 ∈ S2 ∧ p1 + p2 = (3, 3) ∧
  (∀ p ∈ S1, F1 p1 + pay q p1 ≤ F1 p + pay q p) ∧
  (∀ p ∈ S2, F2 p2 + pay q p2 ≤ F2 p + pay q p)

theorem no_linear_equilibrium : ¬ ∃ q p1 p2, IsEq q p1 p2 := by
  rintro ⟨q, p1, p2, h1, h2, hsum, br1, -⟩
  simp only [S2, List.mem_singleton] at h2
  subst h2
  -- the target forces mine 1 to (1,1)
  have hp1 : p1 = (1, 1) := by
    obtain ⟨a, b⟩ := p1
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
    ext <;> simp <;> omega
  subst hp1
  have e1 := br1 (0, 2) (by simp [S1])
  have e2 := br1 (2, 0) (by simp [S1])
  simp [F1, pay] at e1 e2
  linarith

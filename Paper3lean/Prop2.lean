import Mathlib

noncomputable section

/-!
# Proposition 2: series stages break aggregate-power pricing (T = 2, two mines)

Mine 1 has two adjustable stages in series (mining, then hoisting), one unit each with unit
power, and a bin of capacity 1 between them that starts and ends empty.  Each stage must run
exactly one unit-period over the two periods.  Mining in period 1 costs 1; every other
stage-period costs 0 (separable, linear and hence convex per period).  Mine 2 has a single plan
with power profile (2,2).  The target is (3,3).

A plan of mine 1 is `((a, b), (c, d))`: mining runs `a` units in period 1 and `b` in period 2,
hoisting runs `c` and `d`.  Everything below is derived from this stage model.
-/

namespace Prop2

/-- A stage plan of mine 1: ((mining p1, mining p2), (hoisting p1, hoisting p2)). -/
abbrev Plan := (ℕ × ℕ) × (ℕ × ℕ)

/-- Feasibility: unit counts in {0,1}, one unit-period per stage, bin level in [0,1].
The bin level after period 1 is `a - c` (empty start); after period 2 it is 0 by the totals. -/
def Feas (x : Plan) : Prop :=
  x.1.1 ≤ 1 ∧ x.1.2 ≤ 1 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1 ∧
  x.1.1 + x.1.2 = 1 ∧ x.2.1 + x.2.2 = 1 ∧ x.2.1 ≤ x.1.1

/-- Aggregate power profile (unit powers equal to 1). -/
def power (x : Plan) : ℕ × ℕ := (x.1.1 + x.2.1, x.1.2 + x.2.2)

/-- Cost: mining in period 1 costs 1, everything else 0. -/
def cost (x : Plan) : ℝ := x.1.1

/-- Mine 1's payment-adjusted cost under period power prices `q`. -/
def obj (q : ℝ × ℝ) (x : Plan) : ℝ := cost x + q.1 * (power x).1 + q.2 * (power x).2

/-- A linear power-price equilibrium: mine 2 supplies (2,2), mine 1 supplies the rest with a
feasible plan that is a best response to `q` among all feasible plans. -/
def IsEq (q : ℝ × ℝ) (x : Plan) : Prop :=
  Feas x ∧ power x + (2, 2) = (3, 3) ∧ ∀ y, Feas y → obj q x ≤ obj q y

/-- The cost is separable over (stage, period) with each term convex in the unit count
(it is linear), and unit steps are equal; yet no linear power price exists. -/
theorem no_linear_equilibrium : ¬ ∃ q x, IsEq q x := by
  rintro ⟨q, ⟨⟨a, b⟩, ⟨c, d⟩⟩, hf, hsum, hbr⟩
  obtain ⟨ha, hb, hc, hd, h1, h2, hbin⟩ := hf
  dsimp only at ha hb hc hd h1 h2 hbin
  simp only [power, Prod.mk_add_mk, Prod.mk.injEq] at hsum
  obtain ⟨hs1, hs2⟩ := hsum
  -- the target forces the plan "mine in period 1, hoist in period 2"
  have hA : a = 1 := by omega
  have hB : b = 0 := by omega
  have hC : c = 0 := by omega
  have hD : d = 1 := by omega
  subst hA hB hC hD
  -- deviation 1: mine and hoist in period 2, profile (0,2), cost 0
  have e1 := hbr ((0, 1), (0, 1)) (by simp [Feas])
  -- deviation 2: mine and hoist in period 1, profile (2,0), cost 1
  have e2 := hbr ((1, 0), (1, 0)) (by simp [Feas])
  simp [obj, cost, power] at e1 e2
  linarith

/-- The profile (1,1) is realized only by mining first (the bin starts empty). -/
theorem profile_11_unique (x : Plan) (hf : Feas x) (hp : power x = (1, 1)) :
    x = ((1, 0), (0, 1)) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨ha, hb, hc, hd, h1, h2, hbin⟩ := hf
  dsimp only at ha hb hc hd h1 h2 hbin
  simp only [power, Prod.mk.injEq] at hp
  obtain ⟨p1, p2⟩ := hp
  have : a = 1 := by omega
  have : b = 0 := by omega
  have : c = 0 := by omega
  have : d = 1 := by omega
  subst_vars; rfl

end Prop2

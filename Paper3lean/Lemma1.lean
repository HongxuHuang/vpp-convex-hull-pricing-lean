import Mathlib

noncomputable section

/-!
# Lemma 1 (two mines, stage pricing): integer decomposition property

In cumulative coordinates `Y : ι → ℤ` (ι = stage × period), every constraint of a mine is an
integer interval bound on a difference `Y a - Y b`, where either index may be the constant
zero node (`none`), which also covers absolute bounds such as `Y_{s,T} = Q_s`.

We show: if an integer vector `Z` is the sum of a point of `conv X₁` and a point of `conv X₂`,
then `Z = Y₁ + Y₂` with `Y₁ ∈ X₁`, `Y₂ ∈ X₂`.  The two mines may have *different*
constraint lists; the proof rounds the real point down (mine 1) and up (mine 2).
-/

open Set
open scoped Pointwise

variable {ι : Type*}

/-- A difference constraint `lo ≤ y a - y b ≤ hi`; `none` is the zero node. -/
structure DC (ι : Type*) where
  a : Option ι
  b : Option ι
  lo : ℤ
  hi : ℤ

/-- Extend a vector by the zero node. -/
def zext {R : Type*} [Zero R] (y : ι → R) : Option ι → R
  | none => 0
  | some i => y i

def DC.satR (c : DC ι) (y : ι → ℝ) : Prop :=
  (c.lo : ℝ) ≤ zext y c.a - zext y c.b ∧ zext y c.a - zext y c.b ≤ c.hi

def DC.satZ (c : DC ι) (Y : ι → ℤ) : Prop :=
  c.lo ≤ zext Y c.a - zext Y c.b ∧ zext Y c.a - zext Y c.b ≤ c.hi

/-- Integer feasible set of a mine. -/
def X (C : List (DC ι)) : Set (ι → ℤ) := {Y | ∀ c ∈ C, c.satZ Y}

/-- Real relaxation of a mine's constraints. -/
def P (C : List (DC ι)) : Set (ι → ℝ) := {y | ∀ c ∈ C, c.satR y}

/-- Embedding of integer vectors into real vectors. -/
def emb (Y : ι → ℤ) : ι → ℝ := fun i => (Y i : ℝ)

lemma floor_diff {x y : ℝ} {lo hi : ℤ} (h1 : (lo : ℝ) ≤ x - y) (h2 : x - y ≤ hi) :
    lo ≤ ⌊x⌋ - ⌊y⌋ ∧ ⌊x⌋ - ⌊y⌋ ≤ hi := by
  have a1 := Int.floor_le x
  have a2 := Int.sub_one_lt_floor x
  have b1 := Int.floor_le y
  have b2 := Int.sub_one_lt_floor y
  constructor
  · have h : ((lo - 1 : ℤ) : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp h
    omega
  · have h : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < ((hi + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp h
    omega

lemma ceil_diff {x y : ℝ} {lo hi : ℤ} (h1 : (lo : ℝ) ≤ x - y) (h2 : x - y ≤ hi) :
    lo ≤ ⌈x⌉ - ⌈y⌉ ∧ ⌈x⌉ - ⌈y⌉ ≤ hi := by
  have a1 := Int.le_ceil x
  have a2 := Int.ceil_lt_add_one x
  have b1 := Int.le_ceil y
  have b2 := Int.ceil_lt_add_one y
  constructor
  · have h : ((lo - 1 : ℤ) : ℝ) < ((⌈x⌉ - ⌈y⌉ : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp h
    omega
  · have h : ((⌈x⌉ - ⌈y⌉ : ℤ) : ℝ) < ((hi + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp h
    omega

lemma ext_floor (y : ι → ℝ) (o : Option ι) : zext (fun i => ⌊y i⌋) o = ⌊zext y o⌋ := by
  cases o <;> simp [zext]

lemma ext_ceil (y : ι → ℝ) (o : Option ι) : zext (fun i => ⌈y i⌉) o = ⌈zext y o⌉ := by
  cases o <;> simp [zext]

lemma ext_emb (Y : ι → ℤ) (o : Option ι) : zext (emb Y) o = ((zext Y o : ℤ) : ℝ) := by
  cases o <;> simp [zext, emb]

lemma ext_combo (y z : ι → ℝ) (a b : ℝ) (o : Option ι) :
    zext (a • y + b • z) o = a * zext y o + b * zext z o := by
  cases o <;> simp [zext]

/-- Rounding down preserves integer difference constraints. -/
lemma floor_mem {C : List (DC ι)} {y : ι → ℝ} (hy : y ∈ P C) : (fun i => ⌊y i⌋) ∈ X C := by
  intro c hc
  obtain ⟨h1, h2⟩ := hy c hc
  simp only [DC.satZ, ext_floor]
  exact floor_diff h1 h2

/-- Rounding up preserves integer difference constraints. -/
lemma ceil_mem {C : List (DC ι)} {y : ι → ℝ} (hy : y ∈ P C) : (fun i => ⌈y i⌉) ∈ X C := by
  intro c hc
  obtain ⟨h1, h2⟩ := hy c hc
  simp only [DC.satZ, ext_ceil]
  exact ceil_diff h1 h2

lemma convex_P (C : List (DC ι)) : Convex ℝ (P C) := by
  intro y hy z hz a b ha hb hab c hc
  obtain ⟨y1, y2⟩ := hy c hc
  obtain ⟨z1, z2⟩ := hz c hc
  simp only [DC.satR, ext_combo]
  have e : (c.lo : ℝ) = a * c.lo + b * c.lo := by rw [← add_mul, hab, one_mul]
  have e' : (c.hi : ℝ) = a * c.hi + b * c.hi := by rw [← add_mul, hab, one_mul]
  constructor
  · rw [e]; nlinarith [mul_le_mul_of_nonneg_left y1 ha, mul_le_mul_of_nonneg_left z1 hb]
  · rw [e']; nlinarith [mul_le_mul_of_nonneg_left y2 ha, mul_le_mul_of_nonneg_left z2 hb]

lemma emb_X_subset_P (C : List (DC ι)) : emb '' X C ⊆ P C := by
  rintro _ ⟨Y, hY, rfl⟩ c hc
  obtain ⟨h1, h2⟩ := hY c hc
  simp only [DC.satR, ext_emb]
  constructor <;> [exact_mod_cast h1; exact_mod_cast h2]

lemma convexHull_subset_P (C : List (DC ι)) : convexHull ℝ (emb '' X C) ⊆ P C :=
  convexHull_min (emb_X_subset_P C) (convex_P C)

/-- **Lemma 1 (IDP for two mines).** -/
theorem idp_two (C₁ C₂ : List (DC ι)) (Z : ι → ℤ)
    (hZ : emb Z ∈ convexHull ℝ (emb '' X C₁) + convexHull ℝ (emb '' X C₂)) :
    ∃ Y₁ ∈ X C₁, ∃ Y₂ ∈ X C₂, Y₁ + Y₂ = Z := by
  obtain ⟨y₁, h₁, y₂, h₂, hs⟩ := hZ
  have p₁ := convexHull_subset_P C₁ h₁
  have p₂ := convexHull_subset_P C₂ h₂
  refine ⟨fun i => ⌊y₁ i⌋, floor_mem p₁, fun i => ⌈y₂ i⌉, ceil_mem p₂, ?_⟩
  funext i
  have hi : y₁ i + y₂ i = (Z i : ℝ) := by
    have := congrFun hs i; simpa [emb] using this
  have : y₂ i = (Z i : ℝ) - y₁ i := by linarith
  simp only [Pi.add_apply, this]
  rw [show (Z i : ℝ) - y₁ i = -(y₁ i - Z i) by ring, Int.ceil_neg, Int.floor_sub_intCast]
  ring

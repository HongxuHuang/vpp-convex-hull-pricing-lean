import Mathlib

/-!
# Potentials on a finite weighted digraph

If no closed walk has negative weight, then a node potential `p` with
`p v - p u ≤ w u v` on every arc exists (shortest-walk distances, Bellman–Ford).
We also show that a negative closed walk can be shortened to one whose vertices are
distinct, which is what cycle augmentation in `Flow.lean` needs.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Walks

variable {V : Type*}

/-- consecutive pairs of a vertex list -/
def pairs : List V → List (V × V)
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

@[simp] lemma pairs_nil : pairs ([] : List V) = [] := rfl
@[simp] lemma pairs_single (a : V) : pairs [a] = [] := rfl
@[simp] lemma pairs_cons_cons (a b : V) (l : List V) :
    pairs (a :: b :: l) = (a, b) :: pairs (b :: l) := rfl

lemma pairs_append (l₁ l₂ : List V) (x : V) :
    pairs (l₁ ++ x :: l₂) = pairs (l₁ ++ [x]) ++ pairs (x :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [List.cons_append] at ih ⊢; simp [ih]

lemma pairs_map_snd : ∀ (a : V) (l : List V), (pairs (a :: l)).map Prod.snd = l
  | _, [] => rfl
  | a, b :: l => by simp [pairs_map_snd b l]

lemma pairs_map_fst : ∀ (a : V) (l : List V), (pairs (a :: l)).map Prod.fst = (a :: l).dropLast
  | _, [] => rfl
  | a, b :: l => by simp [pairs_map_fst b l]

lemma pairs_closed_fst (x : V) (l : List V) :
    (pairs (x :: (l ++ [x]))).map Prod.fst = x :: l := by
  rw [pairs_map_fst, ← List.cons_append, List.dropLast_concat]

lemma pairs_closed_snd (x : V) (l : List V) :
    (pairs (x :: (l ++ [x]))).map Prod.snd = l ++ [x] := pairs_map_snd x _

lemma exists_dup_split [DecidableEq V] :
    ∀ l : List V, ¬ l.Nodup → ∃ (A B C : List V) (y : V), l = A ++ y :: (B ++ y :: C)
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    by_cases ha : a ∈ l
    · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
      exact ⟨[], B, C, a, by simp⟩
    · have : ¬ l.Nodup := fun hl => h (List.nodup_cons.2 ⟨ha, hl⟩)
      obtain ⟨A, B, C, y, rfl⟩ := exists_dup_split l this
      exact ⟨a :: A, B, C, y, by simp⟩

variable (adj : V → V → Prop) (w : V → V → ℝ)

def Valid (l : List V) : Prop := ∀ p ∈ pairs l, adj p.1 p.2

def wt (l : List V) : ℝ := ((pairs l).map (fun p => w p.1 p.2)).sum

/-- every closed walk has nonnegative weight -/
def NoNegCycle : Prop :=
  ∀ (x : V) (l : List V), Valid adj (x :: (l ++ [x])) → 0 ≤ wt w (x :: (l ++ [x]))

variable {adj w}

lemma valid_append (l₁ l₂ : List V) (x : V) :
    Valid adj (l₁ ++ x :: l₂) ↔ Valid adj (l₁ ++ [x]) ∧ Valid adj (x :: l₂) := by
  unfold Valid; rw [pairs_append]; simp only [List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

lemma wt_append (l₁ l₂ : List V) (x : V) :
    wt w (l₁ ++ x :: l₂) = wt w (l₁ ++ [x]) + wt w (x :: l₂) := by
  unfold wt; rw [pairs_append, List.map_append, List.sum_append]

lemma valid_cons_cons (a b : V) (l : List V) :
    Valid adj (a :: b :: l) ↔ adj a b ∧ Valid adj (b :: l) := by
  simp [Valid]

lemma wt_cons_cons (a b : V) (l : List V) : wt w (a :: b :: l) = w a b + wt w (b :: l) := by
  simp [wt]

/-- Removing closed sub-walks: any walk can be replaced by one with the same start, at most
`card V` vertices, and no larger weight. -/
lemma shorten [Fintype V] [DecidableEq V] (hneg : NoNegCycle adj w) :
    ∀ (n : ℕ) (l : List V), l.length ≤ n → Valid adj l →
      ∃ l', l'.head? = l.head? ∧ l'.length ≤ Fintype.card V ∧ Valid adj l' ∧ wt w l' ≤ wt w l := by
  intro n
  induction n with
  | zero =>
    intro l hl hv
    refine ⟨l, rfl, by omega, hv, le_rfl⟩
  | succ n ih =>
    intro l hl hv
    by_cases hnd : l.Nodup
    · exact ⟨l, rfl, hnd.length_le_card, hv, le_rfl⟩
    obtain ⟨A, B, C, y, rfl⟩ := exists_dup_split l hnd
    have e1 : A ++ y :: (B ++ y :: C) = (A ++ y :: B) ++ y :: C := by simp
    have hv' := hv
    rw [valid_append A _ y, show y :: (B ++ y :: C) = (y :: B) ++ y :: C by simp,
      valid_append (y :: B) C y] at hv'
    obtain ⟨hA, hB, hC⟩ := hv'
    have hcyc : 0 ≤ wt w (y :: (B ++ [y])) := hneg y B (by simpa using hB)
    have hw : wt w (A ++ y :: (B ++ y :: C)) = wt w (A ++ [y]) + wt w (y :: (B ++ [y]))
        + wt w (y :: C) := by
      rw [wt_append A _ y, show y :: (B ++ y :: C) = (y :: B) ++ y :: C by simp,
        wt_append (y :: B) C y]
      simp only [List.cons_append]; ring
    have hlen : (A ++ y :: C).length ≤ n := by simp at hl ⊢; omega
    obtain ⟨l', hh, hlc, hvl, hwl⟩ := ih (A ++ y :: C) hlen ((valid_append _ _ _).2 ⟨hA, hC⟩)
    refine ⟨l', ?_, hlc, hvl, ?_⟩
    · rw [hh]; cases A <;> simp
    · rw [hw]; rw [wt_append A C y] at hwl; linarith

/-- Bellman–Ford: no negative closed walk gives a feasible potential. -/
theorem potential_exists [Fintype V] [DecidableEq V] (hneg : NoNegCycle adj w) :
    ∃ p : V → ℝ, ∀ u v, adj u v → p v - p u ≤ w u v := by
  let S : V → Set (List V) := fun v =>
    {l | (v :: l).length ≤ Fintype.card V ∧ Valid adj (v :: l)}
  have hfin : ∀ v, (S v).Finite := fun v =>
    (List.finite_length_le V (Fintype.card V)).subset (fun l hl => by
      simp only [S, Set.mem_ofPred_eq, List.length_cons] at hl ⊢; omega)
  have hne : ∀ v, (S v).Nonempty := fun v =>
    ⟨[], by
      simp only [S, Set.mem_ofPred_eq, List.length_cons, List.length_nil, zero_add]
      exact ⟨Fintype.card_pos_iff.mpr ⟨v⟩, by simp [Valid]⟩⟩
  have hmin : ∀ v, ∃ l ∈ S v, ∀ l' ∈ S v, wt w (v :: l) ≤ wt w (v :: l') := fun v =>
    Set.exists_min_image (S v) (fun l => wt w (v :: l)) (hfin v) (hne v)
  choose L hL hLmin using hmin
  refine ⟨fun v => -wt w (v :: L v), fun u v huv => ?_⟩
  have hv : Valid adj (u :: v :: L v) := (valid_cons_cons _ _ _).2 ⟨huv, (hL v).2⟩
  obtain ⟨l', hh, hlc, hvl, hwl⟩ := shorten hneg _ (u :: v :: L v) le_rfl hv
  obtain ⟨l'', rfl⟩ : ∃ l'', l' = u :: l'' := by
    cases l' with
    | nil => simp at hh
    | cons a l'' => simp at hh; exact ⟨l'', by rw [hh]⟩
  have h1 := hLmin u l'' ⟨hlc, hvl⟩
  rw [wt_cons_cons] at hwl
  simp only; linarith

/-- A negative closed walk can be taken with pairwise distinct vertices. -/
lemma neg_cycle_nodup [DecidableEq V] :
    ∀ (n : ℕ) (x : V) (l : List V), l.length ≤ n → Valid adj (x :: (l ++ [x])) →
      wt w (x :: (l ++ [x])) < 0 →
      ∃ (x' : V) (l' : List V), (x' :: l').Nodup ∧ Valid adj (x' :: (l' ++ [x'])) ∧
        wt w (x' :: (l' ++ [x'])) < 0 := by
  intro n
  induction n with
  | zero =>
    intro x l hl hv hw
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨x, [], by simp, hv, hw⟩
  | succ n ih =>
    intro x l hl hv hw
    by_cases hnd : (x :: l).Nodup
    · exact ⟨x, l, hnd, hv, hw⟩
    obtain ⟨A, B, C, y, hsplit⟩ := exists_dup_split _ hnd
    have hfull : x :: (l ++ [x]) = A ++ y :: (B ++ y :: (C ++ [x])) := by
      rw [← List.cons_append, hsplit]; simp
    rw [hfull] at hv hw
    have hv' := hv
    rw [valid_append A _ y, show y :: (B ++ y :: (C ++ [x])) = (y :: B) ++ y :: (C ++ [x]) by simp,
      valid_append (y :: B) _ y] at hv'
    obtain ⟨hA, hB, hC⟩ := hv'
    rw [wt_append A _ y, show y :: (B ++ y :: (C ++ [x])) = (y :: B) ++ y :: (C ++ [x]) by simp,
      wt_append (y :: B) _ y] at hw
    have hlenx : (x :: l).length = (A ++ y :: (B ++ y :: C)).length := by rw [hsplit]
    simp only [List.length_cons, List.length_append] at hlenx
    by_cases h1 : wt w (y :: (B ++ [y])) < 0
    · exact ih y B (by omega) (by simpa using hB) h1
    · -- the remaining closed walk starting at `x`
      have hrest : wt w (A ++ y :: (C ++ [x])) < 0 := by
        rw [wt_append A _ y]; simp only [List.cons_append] at hw h1 ⊢; linarith
      have hvr : Valid adj (A ++ y :: (C ++ [x])) := (valid_append _ _ _).2 ⟨hA, hC⟩
      cases A with
      | nil =>
        have hxy : x = y := by simp at hsplit; exact hsplit.1
        subst hxy
        exact ih x C (by omega) (by simpa using hvr) (by simpa using hrest)
      | cons a A' =>
        have hxa : x = a := by simp at hsplit; exact hsplit.1
        subst hxa
        refine ih x (A' ++ y :: C) (by simp at hlenx ⊢; omega) (by simpa using hvr) (by simpa using hrest)

end Walks

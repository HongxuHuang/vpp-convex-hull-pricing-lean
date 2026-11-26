import Paper3lean.Perturb

/-!
# Steinitz lemma (constant `m`, any norm on `ℝᵐ`; here the sup norm)

Vectors `v k`, `k ∈ s`, with `‖v k‖ ≤ 1` and `∑ v = 0` can be ordered so that every prefix sum
has norm at most `m` (Grinberg–Sevast'yanov 1980). Proof by the vertex argument: at each step a
point of `[0,1]^A` satisfying `m + 1` linear equalities is pushed to one with at most `m + 1`
fractional coordinates, which forces a zero coordinate; that index goes last.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset Classical

/-- More than `dim V` vectors are linearly dependent. -/
theorem exists_relation' {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : Finset ι) (v : ι → V) (h : Module.finrank ℝ V < s.card) :
    ∃ f : ι → ℝ, ∑ i ∈ s, f i • v i = 0 ∧ ∃ i ∈ s, f i ≠ 0 := by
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

variable {κ : Type*} {m : ℕ}

/-- fractional coordinates -/
def fracIdx (A : Finset κ) (α : κ → ℝ) : Finset κ := A.filter (fun k => 0 < α k ∧ α k < 1)

/-- Pushing a box point to a near-vertex while keeping `∑ α • v` and `∑ α`. -/
theorem box_vertex (v : κ → (Fin m → ℝ)) (A : Finset κ) (α : κ → ℝ)
    (h01 : ∀ k ∈ A, 0 ≤ α k ∧ α k ≤ 1) :
    ∃ β : κ → ℝ, (∀ k ∈ A, 0 ≤ β k ∧ β k ≤ 1) ∧
      ∑ k ∈ A, β k • v k = ∑ k ∈ A, α k • v k ∧ ∑ k ∈ A, β k = ∑ k ∈ A, α k ∧
      (fracIdx A β).card ≤ m + 1 := by
  induction hn : (fracIdx A α).card using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  by_cases hF : (fracIdx A α).card ≤ m + 1
  · exact ⟨α, h01, rfl, rfl, hF⟩
  push Not at hF
  set Fr := fracIdx A α with hFr
  have hFrA : Fr ⊆ A := Finset.filter_subset _ _
  have hdim : Module.finrank ℝ ((Fin m → ℝ) × ℝ) < Fr.card := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; omega
  obtain ⟨g, hrel, k0, hk0, hgk0⟩ := exists_relation' Fr (fun k => (v k, (1 : ℝ))) hdim
  have hrel1 : ∑ k ∈ Fr, g k • v k = 0 := by
    have := congrArg Prod.fst hrel; simpa [Prod.fst_sum] using this
  have hrel2 : ∑ k ∈ Fr, g k = 0 := by
    have := congrArg Prod.snd hrel; simpa [Prod.snd_sum] using this
  set G : κ → ℝ := fun k => if k ∈ Fr then g k else 0 with hG
  have hfr : ∀ k ∈ Fr, 0 < α k ∧ α k < 1 := fun k hk => (Finset.mem_filter.mp hk).2
  obtain ⟨t, ht0, htnn, k, hkS, hkneg, hk0'⟩ := exists_step (Fr ×ˢ (univ : Finset Bool))
    (fun k => if k.2 then α k.1 else 1 - α k.1) (fun k => if k.2 then G k.1 else -G k.1)
    (by
      rintro ⟨k, b⟩ hk
      have := hfr k (Finset.mem_product.mp hk).1
      cases b <;> simp <;> linarith)
    (by
      have hG0 : G k0 ≠ 0 := by simp [hG, hk0, hgk0]
      rcases lt_or_gt_of_ne hG0 with h | h
      · exact ⟨(k0, true), Finset.mem_product.mpr ⟨hk0, Finset.mem_univ _⟩, by simpa using h⟩
      · exact ⟨(k0, false), Finset.mem_product.mpr ⟨hk0, Finset.mem_univ _⟩, by simpa using h⟩)
  set β : κ → ℝ := fun k => α k + t * G k with hβ
  have hGout : ∀ k, k ∉ Fr → G k = 0 := fun k hk => by simp [hG, hk]
  have hb01 : ∀ k ∈ A, 0 ≤ β k ∧ β k ≤ 1 := by
    intro k hk
    by_cases hkF : k ∈ Fr
    · have h1 := htnn (k, true) (Finset.mem_product.mpr ⟨hkF, Finset.mem_univ _⟩)
      have h2 := htnn (k, false) (Finset.mem_product.mpr ⟨hkF, Finset.mem_univ _⟩)
      simp at h1 h2
      exact ⟨by simp only [hβ]; linarith, by simp only [hβ]; linarith⟩
    · simp only [hβ, hGout k hkF, mul_zero, add_zero]; exact h01 k hk
  have hGsum : ∀ (f : κ → (Fin m → ℝ)), ∑ k ∈ A, G k • f k = ∑ k ∈ Fr, g k • f k := by
    intro f
    simp only [hG, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hFrA]
  have hGsum' : ∑ k ∈ A, G k = ∑ k ∈ Fr, g k := by
    simp only [hG, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hFrA]
  have hsv : ∑ k ∈ A, β k • v k = ∑ k ∈ A, α k • v k := by
    simp only [hβ, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hGsum, hrel1,
      smul_zero, add_zero]
  have hs : ∑ k ∈ A, β k = ∑ k ∈ A, α k := by
    simp only [hβ, Finset.sum_add_distrib, ← Finset.mul_sum, hGsum', hrel2, mul_zero, add_zero]
  have hsub : fracIdx A β ⊆ Fr := by
    intro k hk
    obtain ⟨hkA, hkf⟩ := Finset.mem_filter.mp hk
    by_contra hkF
    have : β k = α k := by simp [hβ, hGout k hkF]
    exact hkF (Finset.mem_filter.mpr ⟨hkA, this ▸ hkf⟩)
  have hlt : (fracIdx A β).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    obtain ⟨k, b⟩ := k
    have hkF := (Finset.mem_product.mp hkS).1
    refine ⟨k, hkF, fun hmem => ?_⟩
    have := (Finset.mem_filter.mp hmem).2
    cases b
    · simp at hk0'
      have : β k = 1 := by simp only [hβ]; linarith
      linarith [this ▸ (Finset.mem_filter.mp hmem).2.2]
    · simp at hk0'
      have : β k = 0 := by simp only [hβ]; linarith
      linarith [this ▸ (Finset.mem_filter.mp hmem).2.1]
  obtain ⟨β', h1, h2, h3, h4⟩ := ih _ hlt β hb01 rfl
  exact ⟨β', h1, h2.trans hsv, h3.trans hs, h4⟩

lemma norm_list_sum_le_length (v : κ → (Fin m → ℝ)) (hv : ∀ k, ‖v k‖ ≤ 1) (l : List κ) :
    ‖(l.map v).sum‖ ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (v a) (l.map v).sum, hv a]

theorem steinitz_core (v : κ → (Fin m → ℝ)) (hv : ∀ k, ‖v k‖ ≤ 1) :
    ∀ (n : ℕ) (A : Finset κ) (α : κ → ℝ), A.card = n → m ≤ n →
      (∀ k ∈ A, 0 ≤ α k ∧ α k ≤ 1) → ∑ k ∈ A, α k = (n : ℝ) - m →
      ∑ k ∈ A, α k • v k = 0 →
      ∃ l : List κ, l.Nodup ∧ l.toFinset = A ∧ ∀ j, ‖((l.take j).map v).sum‖ ≤ m := by
  intro n
  induction n with
  | zero =>
    intro A α hA hm _ _ _
    refine ⟨A.toList, Finset.nodup_toList A, Finset.toList_toFinset A, fun j => ?_⟩
    have := norm_list_sum_le_length v hv (A.toList.take j)
    have hlen : (A.toList.take j).length ≤ m := by
      simp [List.length_take, Finset.length_toList, hA]
    exact this.trans (by exact_mod_cast hlen)
  | succ n' ih =>
    intro A α hA hm h01 hsum hsv
    rcases Nat.eq_or_lt_of_le hm with heq | hlt
    · refine ⟨A.toList, Finset.nodup_toList A, Finset.toList_toFinset A, fun j => ?_⟩
      have := norm_list_sum_le_length v hv (A.toList.take j)
      have hlen : (A.toList.take j).length ≤ m := by
        simp [List.length_take, Finset.length_toList, hA, heq]
      exact this.trans (by exact_mod_cast hlen)
    have hm' : m ≤ n' := by omega
    -- scale weights down to total n' - m
    have hden : (0 : ℝ) < (n' + 1 : ℕ) - m := by
      have : (m : ℝ) < (n' + 1 : ℕ) := by exact_mod_cast hlt
      linarith
    set r : ℝ := ((n' : ℝ) - m) / ((n' + 1 : ℕ) - m) with hr
    have hmn : (m : ℝ) ≤ n' := by exact_mod_cast hm'
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hden.le
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one hden]; push_cast; linarith
    obtain ⟨β, hb01, hbv, hbs, hbfrac⟩ := box_vertex v A (fun k => α k * r)
      (fun k hk => ⟨mul_nonneg (h01 k hk).1 hr0,
        by nlinarith [(h01 k hk).1, (h01 k hk).2]⟩)
    have hbv0 : ∑ k ∈ A, β k • v k = 0 := by
      rw [hbv]; simp only [mul_comm _ r, mul_smul, ← Finset.smul_sum, hsv, smul_zero]
    have hbs' : ∑ k ∈ A, β k = (n' : ℝ) - m := by
      rw [hbs, ← Finset.sum_mul, hsum, hr]
      field_simp
    -- some coordinate is zero
    have hzero : ∃ j ∈ A, β j = 0 := by
      by_contra hcon
      push Not at hcon
      have hpos : ∀ k ∈ A, 0 < β k := fun k hk => lt_of_le_of_ne (hb01 k hk).1 (hcon k hk).symm
      set Fq := fracIdx A β
      have hsplit := Finset.sum_filter_add_sum_filter_not A (fun k => 0 < β k ∧ β k < 1) β
      have hone : ∀ k ∈ A.filter (fun k => ¬ (0 < β k ∧ β k < 1)), β k = 1 := by
        intro k hk
        obtain ⟨hkA, hk'⟩ := Finset.mem_filter.mp hk
        push Not at hk'
        exact le_antisymm (hb01 k hkA).2 (hk' (hpos k hkA))
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
      have hcard := Finset.card_filter_add_card_filter_not
        (s := A) (fun k => 0 < β k ∧ β k < 1)
      have hFq : (A.filter (fun k => 0 < β k ∧ β k < 1)).card ≤ m + 1 := hbfrac
      rcases (A.filter (fun k => 0 < β k ∧ β k < 1)).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty] at hsplit
        rw [he, Finset.card_empty] at hcard
        have : ((A.filter (fun k => ¬ (0 < β k ∧ β k < 1))).card : ℝ) = n' + 1 := by
          exact_mod_cast (by omega : (A.filter (fun k => ¬ (0 < β k ∧ β k < 1))).card = n' + 1)
        linarith
      · have hp : 0 < ∑ k ∈ A.filter (fun k => 0 < β k ∧ β k < 1), β k :=
          Finset.sum_pos (fun k hk => (Finset.mem_filter.mp hk).2.1) hne
        have : ((A.filter (fun k => ¬ (0 < β k ∧ β k < 1))).card : ℝ) ≥ (n' : ℝ) - m := by
          have h' : n' - m ≤ (A.filter (fun k => ¬ (0 < β k ∧ β k < 1))).card := by omega
          have : ((n' - m : ℕ) : ℝ) = (n' : ℝ) - m := by push_cast [Nat.cast_sub hm']; ring
          rw [← this]; exact_mod_cast h'
        linarith
    obtain ⟨j, hjA, hj0⟩ := hzero
    set A' := A.erase j
    have hA' : A'.card = n' := by rw [Finset.card_erase_of_mem hjA, hA]; rfl
    have hs' : ∑ k ∈ A', β k = (n' : ℝ) - m := by
      rw [Finset.sum_erase _ hj0, hbs']
    have hsv' : ∑ k ∈ A', β k • v k = 0 := by
      rw [Finset.sum_erase _ (by rw [hj0, zero_smul]), hbv0]
    obtain ⟨l', hl'nd, hl'A, hl'b⟩ := ih A' β hA' hm' (fun k hk => hb01 k (Finset.mem_of_mem_erase hk))
      hs' hsv'
    have hjl' : j ∉ l' := by
      intro h
      have : j ∈ l'.toFinset := List.mem_toFinset.mpr h
      rw [hl'A] at this
      exact Finset.notMem_erase j A this
    refine ⟨l' ++ [j], ?_, ?_, fun i => ?_⟩
    · exact List.nodup_append.mpr ⟨hl'nd, List.nodup_singleton j,
        by simp; intro a ha h; exact hjl' (h ▸ ha)⟩
    · rw [List.toFinset_append, hl'A]; ext x; by_cases hx : x = j <;> simp [hx, hjA, A', Finset.mem_erase]
    · by_cases hi : i ≤ l'.length
      · rw [List.take_append_of_le_length hi]; exact hl'b i
      · push Not at hi
        rw [List.take_of_length_le (by simp; omega)]
        have hnd : (l' ++ [j]).Nodup :=
          List.nodup_append.mpr ⟨hl'nd, List.nodup_singleton j,
            by simp; intro a ha h; exact hjl' (h ▸ ha)⟩
        have hset : (l' ++ [j]).toFinset = A := by
          rw [List.toFinset_append, hl'A]; ext x; by_cases hx : x = j <;> simp [hx, hjA, A', Finset.mem_erase]
        rw [← List.sum_toFinset v hnd, hset]
        have hrw : ∑ k ∈ A, v k = ∑ k ∈ A, (1 - α k) • v k := by
          simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hsv, sub_zero]
        rw [hrw]
        calc ‖∑ k ∈ A, (1 - α k) • v k‖ ≤ ∑ k ∈ A, ‖(1 - α k) • v k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ A, (1 - α k) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [norm_smul, Real.norm_of_nonneg (by linarith [(h01 k hk).2])]
              nlinarith [hv k, (h01 k hk).2]
          _ = m := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, hA]
              ring

/-- **Steinitz lemma.** -/
theorem steinitz (s : Finset κ) (v : κ → (Fin m → ℝ)) (hv : ∀ k ∈ s, ‖v k‖ ≤ 1)
    (h0 : ∑ k ∈ s, v k = 0) :
    ∃ l : List κ, l.Nodup ∧ l.toFinset = s ∧ ∀ j, ‖((l.take j).map v).sum‖ ≤ m := by
  set v' : κ → (Fin m → ℝ) := fun k => if k ∈ s then v k else 0 with hv'
  have hv'1 : ∀ k, ‖v' k‖ ≤ 1 := by
    intro k; by_cases hk : k ∈ s <;> simp [hv', hk, hv k]
  have hcongr : ∀ l : List κ, l.toFinset = s → ∀ j, (l.take j).map v' = (l.take j).map v := by
    intro l hl j
    apply List.map_congr_left
    intro k hk
    have : k ∈ s := by rw [← hl]; exact List.mem_toFinset.mpr (List.mem_of_mem_take hk)
    simp [hv', this]
  suffices h : ∃ l : List κ, l.Nodup ∧ l.toFinset = s ∧ ∀ j, ‖((l.take j).map v').sum‖ ≤ m by
    obtain ⟨l, h1, h2, h3⟩ := h
    exact ⟨l, h1, h2, fun j => by rw [← hcongr l h2 j]; exact h3 j⟩
  by_cases hsm : s.card ≤ m
  · refine ⟨s.toList, Finset.nodup_toList s, Finset.toList_toFinset s, fun j => ?_⟩
    have := norm_list_sum_le_length v' hv'1 (s.toList.take j)
    have hlen : (s.toList.take j).length ≤ m := by
      simp [List.length_take, Finset.length_toList]; omega
    exact this.trans (by exact_mod_cast hlen)
  push Not at hsm
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  set a : ℝ := ((s.card : ℝ) - m) / s.card
  have hms : (m : ℝ) < s.card := by exact_mod_cast hsm
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hpos.le
  have ha1 : a ≤ 1 := by rw [div_le_one hpos]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsum0' : ∑ k ∈ s, v' k = 0 := by
    rw [← h0]; exact Finset.sum_congr rfl fun k hk => by simp [hv', hk]
  exact steinitz_core v' hv'1 s.card s (fun _ => a) rfl hsm.le (fun _ _ => ⟨ha0, ha1⟩)
    (by rw [Finset.sum_const, nsmul_eq_mul]; simp only [a]; field_simp)
    (by rw [← Finset.smul_sum, hsum0', smul_zero])

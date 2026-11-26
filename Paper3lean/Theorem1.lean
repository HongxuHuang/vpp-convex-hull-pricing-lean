import Paper3lean.Theorem2
import Paper3lean.Steinitz

/-!
# Theorem 1: an unconditional, mine-number-free uplift bound

No integer decomposition property is assumed. If the fractional solution `w` is optimal for the
Dantzig–Wolfe master (so `mval w = Z_LD`) and the integer problem is feasible, then some integer
solution costs at most `Z_LD + (m + K) · D` with `K = (2 m (m + 2) R + 1) ^ m`, where `R` bounds
the coordinate range of each mine's plans and `D` bounds each mine's cost range. Neither depends
on the number of mines.

Proof: Shapley–Folkman (`shapley_folkman_cost`), an exchange argument on an integer optimum that
differs from the LP solution on the fewest mines, and the Steinitz lemma (`steinitz`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset Classical

variable {ι : Type*} [Fintype ι] {m : ℕ}

lemma toR_add (x y : Fin m → ℤ) : toR (x + y) = toR x + toR y := by
  funext j; simp [toR]

lemma toR_zero : toR (0 : Fin m → ℤ) = 0 := by funext j; simp [toR]

lemma toR_list_sum (L : List (Fin m → ℤ)) : toR L.sum = (L.map toR).sum := by
  induction L with
  | nil => simp [toR_zero]
  | cons a L ih => simp [toR_add, ih]

lemma norm_toR_sub_le {x y : Fin m → ℤ} {R : ℕ} (h : ∀ j, |x j - y j| ≤ R) :
    ‖toR x - toR y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simp only [Pi.sub_apply, toR, Real.norm_eq_abs]
  have := h j
  exact_mod_cast this

lemma abs_le_of_norm_toR_le {q : Fin m → ℤ} {B : ℕ} (h : ‖toR q‖ ≤ B) (j : Fin m) :
    |q j| ≤ B := by
  have := (pi_norm_le_iff_of_nonneg (by positivity)).mp h j
  simp only [toR, Real.norm_eq_abs] at this
  exact_mod_cast this

variable (X : ι → Finset (Fin m → ℤ))

/-- **Theorem 1.** -/
theorem uplift_bound_unconditional (c : ι → (Fin m → ℤ) → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, c i x ≤ c i y + D)
    (R : ℕ) (hR : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ∀ j, |x j - y j| ≤ R)
    (w : ι → (Fin m → ℤ) → ℝ) (hw : Valid X w) (b : Fin m → ℤ) (hb : agg X w = toR b)
    (hopt : ∀ w', Valid X w' → agg X w' = agg X w → mval X c w ≤ mval X c w')
    (hfeas : ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ ∑ i, z i = b) :
    ∃ z : ι → (Fin m → ℤ), (∀ i, z i ∈ X i) ∧ ∑ i, z i = b ∧
      ∑ i, c i (z i) ≤ mval X c w + (m + (2 * m * (m + 2) * R + 1) ^ m) * D := by
  -- Step 1: at most m fractional mines, same value
  obtain ⟨w', hw', hagg', hval', hcard⟩ := shapley_folkman_cost X c w hw
  have hval_eq : mval X c w' = mval X c w := le_antisymm hval' (hopt w' hw' hagg')
  have hopt' : ∀ w'', Valid X w'' → agg X w'' = agg X w' → mval X c w' ≤ mval X c w'' :=
    fun w'' h1 h2 => hval_eq ▸ hopt w'' h1 (h2.trans hagg')
  set F := fracSet X w' with hFdef
  have hpure : ∀ i, i ∉ F → ∃ x ∈ X i, w' i x = 1 ∧ ∀ y ∈ X i, y ≠ x → w' i y = 0 :=
    fun i hi => pure_of_not_frac X w' hw' i hi
  choose! xp hxpX hxp1 hxp0 using hpure
  have hsingle : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (f : ι → (Fin m → ℤ) → M) (i : ι),
      i ∉ F → ∑ x ∈ X i, w' i x • f i x = f i (xp i) := by
    intro M _ _ f i hi
    rw [Finset.sum_eq_single (xp i)]
    · rw [hxp1 i hi, one_smul]
    · intro y hy hyx; rw [hxp0 i hi y hy hyx, zero_smul]
    · intro h; exact absurd (hxpX i hi) h
  -- Step 2: integer optimum differing from the LP solution on fewest mines
  set S := (Fintype.piFinset X).filter (fun z => ∑ i, z i = b) with hS
  have hSne : S.Nonempty := by
    obtain ⟨z, hzX, hzb⟩ := hfeas
    exact ⟨z, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hzX, hzb⟩⟩
  set cost : (ι → (Fin m → ℤ)) → ℝ := fun z => ∑ i, c i (z i) with hcost
  obtain ⟨zs, hzsS, hzsmin⟩ := Finset.exists_min_image S cost hSne
  set S' := S.filter (fun z => cost z = cost zs) with hS'
  set Nset : (ι → (Fin m → ℤ)) → Finset ι := fun z => Fᶜ.filter (fun i => z i ≠ xp i) with hN
  obtain ⟨z, hzS', hzmin⟩ := Finset.exists_min_image S' (fun z => (Nset z).card)
    ⟨zs, Finset.mem_filter.mpr ⟨hzsS, rfl⟩⟩
  obtain ⟨hzS, hzcost⟩ := Finset.mem_filter.mp hzS'
  obtain ⟨hzX', hzb⟩ := Finset.mem_filter.mp hzS
  have hzX : ∀ i, z i ∈ X i := Fintype.mem_piFinset.mp hzX'
  set N := Nset z with hNz
  have hNF : ∀ i ∈ N, i ∉ F := fun i hi => Finset.mem_compl.mp (Finset.mem_filter.mp hi).1
  have hzoff : ∀ i, i ∉ F → i ∉ N → z i = xp i := by
    intro i hiF hiN
    by_contra h
    exact hiN (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hiF, h⟩)
  -- Step 3: no nonempty zero-sum subset of the differences
  have hnozero : ∀ T ⊆ N, T.Nonempty → ∑ i ∈ T, (z i - xp i) ≠ 0 := by
    intro T hTN hTne hT0
    set z' : ι → (Fin m → ℤ) := fun i => if i ∈ T then xp i else z i with hz'
    set w'' : ι → (Fin m → ℤ) → ℝ :=
      fun i x => if i ∈ T then (if x = z i then 1 else 0) else w' i x with hw''
    have hTF : ∀ i ∈ T, i ∉ F := fun i hi => hNF i (hTN hi)
    have hv'' : Valid X w'' := by
      refine ⟨fun i x hx => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ T
        · simp only [hw'', if_pos hi]; split_ifs <;> norm_num
        · simp only [hw'', if_neg hi]; exact hw'.1 i x hx
      · by_cases hi : i ∈ T
        · simp only [hw'', if_pos hi, Finset.sum_ite_eq', hzX i, if_true]
        · simp only [hw'', if_neg hi]; exact hw'.2 i
    have hmine : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (f : ι → (Fin m → ℤ) → M),
        ∑ i, ∑ x ∈ X i, w'' i x • f i x =
          ∑ i, ∑ x ∈ X i, w' i x • f i x + ∑ i ∈ T, (f i (z i) - f i (xp i)) := by
      intro M _ _ f
      have : ∀ i, ∑ x ∈ X i, w'' i x • f i x = ∑ x ∈ X i, w' i x • f i x +
          (if i ∈ T then f i (z i) - f i (xp i) else 0) := by
        intro i
        by_cases hi : i ∈ T
        · simp only [hw'', if_pos hi, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hzX i,
            if_true, hsingle f i (hTF i hi)]
          abel
        · simp only [hw'', if_neg hi, add_zero]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hagg'' : agg X w'' = agg X w' := by
      unfold agg
      rw [hmine (fun _ x => toR x)]
      have : ∑ i ∈ T, (toR (z i) - toR (xp i)) = 0 := by
        rw [← toR_zero, ← hT0, toR_sum]
        exact Finset.sum_congr rfl fun i _ => (toR_sub _ _).symm
      rw [this, add_zero]
    have hval'' : mval X c w'' = mval X c w' + ∑ i ∈ T, (c i (z i) - c i (xp i)) := by
      unfold mval
      have := hmine (fun i x => c i x)
      simpa [smul_eq_mul] using this
    have hgain : 0 ≤ ∑ i ∈ T, (c i (z i) - c i (xp i)) := by
      have := hopt' w'' hv'' hagg''; linarith
    have hz'S : z' ∈ S := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · by_cases hi : i ∈ T
        · simp only [hz', if_pos hi]; exact hxpX i (hTF i hi)
        · simp only [hz', if_neg hi]; exact hzX i
      · have : ∑ i, z' i = ∑ i, z i - ∑ i ∈ T, (z i - xp i) := by
          have h1 : ∀ i, z' i = z i - (if i ∈ T then z i - xp i else 0) := by
            intro i; by_cases hi : i ∈ T <;> simp [hz', hi]
          simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        rw [this, hT0, sub_zero, hzb]
    have hz'cost : cost z' = cost z - ∑ i ∈ T, (c i (z i) - c i (xp i)) := by
      have h1 : ∀ i, c i (z' i) = c i (z i) - (if i ∈ T then c i (z i) - c i (xp i) else 0) := by
        intro i; by_cases hi : i ∈ T <;> simp [hz', hi]
      simp only [hcost, h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hz'S' : z' ∈ S' := by
      refine Finset.mem_filter.mpr ⟨hz'S, ?_⟩
      have := hzsmin z' hz'S
      rw [hzcost] at *
      linarith
    have hNz' : Nset z' ⊆ N \ T := by
      intro i hi
      obtain ⟨hiF, hne⟩ := Finset.mem_filter.mp hi
      by_cases hiT : i ∈ T
      · simp [hz', hiT] at hne
      · simp only [hz', if_neg hiT] at hne
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hiF, hne⟩, hiT⟩
    have hlt : (Nset z').card < N.card := by
      calc (Nset z').card ≤ (N \ T).card := Finset.card_le_card hNz'
        _ < N.card := by
          rw [Finset.card_sdiff_of_subset hTN]
          have := Finset.card_pos.mpr hTne
          have := Finset.card_le_card hTN
          omega
    exact absurd (hzmin z' hz'S') (not_le.mpr hlt)
  -- Step 4: size of N via Steinitz
  set n := N.card with hn
  set Bd : ℕ := m * (m + 2) * R with hBd
  have hNbound : n ≤ (2 * m * (m + 2) * R + 1) ^ m := by
    rcases Nat.eq_zero_or_pos n with h0 | hnpos
    · rw [h0]; exact Nat.zero_le _
    set y : ι → (Fin m → ℤ) := fun i => z i - xp i with hy
    -- R ≥ 1
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp hnpos
    have hRpos : 0 < R := by
      have hne : z i1 ≠ xp i1 := (Finset.mem_filter.mp hi1).2
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have := hR i1 _ (hzX i1) _ (hxpX i1 (hNF i1 hi1)) j
      have hj' : z i1 j - xp i1 j ≠ 0 := sub_ne_zero.mpr hj
      have : (0 : ℤ) < |z i1 j - xp i1 j| := abs_pos.mpr hj'
      omega
    -- the aggregate gap wv
    set wv : Fin m → ℝ := ∑ i ∈ N, toR (y i) with hwv
    have hwv_eq : wv = ∑ i ∈ F, ((∑ x ∈ X i, w' i x • toR x) - toR (z i)) := by
      have h1 : agg X w' = toR b := hagg'.trans hb
      unfold agg at h1
      rw [← Finset.sum_add_sum_compl F] at h1
      have h2 : ∑ i ∈ Fᶜ, ∑ x ∈ X i, w' i x • toR x = ∑ i ∈ Fᶜ, toR (xp i) :=
        Finset.sum_congr rfl fun i hi => hsingle (fun _ x => toR x) i (Finset.mem_compl.mp hi)
      rw [h2] at h1
      have h3 : toR b = ∑ i ∈ F, toR (z i) + ∑ i ∈ Fᶜ, toR (z i) := by
        rw [← hzb, toR_sum, Finset.sum_add_sum_compl]
      have h4 : ∑ i ∈ Fᶜ, toR (z i) = ∑ i ∈ Fᶜ, toR (xp i) + wv := by
        have hsub : N ⊆ Fᶜ := Finset.filter_subset _ _
        have e1 : wv = ∑ i ∈ Fᶜ, toR (y i) := by
          rw [hwv]
          exact Finset.sum_subset hsub (fun i hi hiN => by
            simp only [hy]; rw [hzoff i (Finset.mem_compl.mp hi) hiN, sub_self, toR_zero])
        rw [e1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hy]; rw [toR_sub]; abel
      have h5 := h1
      rw [h3, h4, add_comm (∑ i ∈ Fᶜ, toR (xp i)) wv, ← add_assoc] at h5
      have h6 := add_right_cancel h5
      rw [Finset.sum_sub_distrib, h6]; abel
    have hwv_norm : ‖wv‖ ≤ m * R := by
      rw [hwv_eq]
      calc ‖∑ i ∈ F, ((∑ x ∈ X i, w' i x • toR x) - toR (z i))‖
          ≤ ∑ i ∈ F, ‖(∑ x ∈ X i, w' i x • toR x) - toR (z i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ F, (R : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hrw : (∑ x ∈ X i, w' i x • toR x) - toR (z i) =
              ∑ x ∈ X i, w' i x • (toR x - toR (z i)) := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw'.2 i, one_smul]
          rw [hrw]
          calc ‖∑ x ∈ X i, w' i x • (toR x - toR (z i))‖
              ≤ ∑ x ∈ X i, ‖w' i x • (toR x - toR (z i))‖ := norm_sum_le _ _
            _ ≤ ∑ x ∈ X i, w' i x * R := by
              apply Finset.sum_le_sum
              intro x hx
              rw [norm_smul, Real.norm_of_nonneg (hw'.1 i x hx)]
              exact mul_le_mul_of_nonneg_left (norm_toR_sub_le (hR i x hx (z i) (hzX i)))
                (hw'.1 i x hx)
            _ = R := by rw [← Finset.sum_mul, hw'.2 i, one_mul]
        _ = F.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    -- scaled vectors
    set s : ℝ := ((m : ℝ) + 1) * R with hs
    have hspos : 0 < s := by positivity
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    set u : ι → (Fin m → ℝ) := fun i => (1 / s) • (toR (y i) - (1 / (n : ℝ)) • wv) with hu
    have hu1 : ∀ i ∈ N, ‖u i‖ ≤ 1 := by
      intro i hi
      have hy1 : ‖toR (y i)‖ ≤ R := by
        rw [hy]; simp only; rw [toR_sub]
        exact norm_toR_sub_le (hR i _ (hzX i) _ (hxpX i (hNF i hi)))
      have h2 : ‖(1 / (n : ℝ)) • wv‖ ≤ m * R := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hnpos
        nlinarith [norm_nonneg wv]
      rw [hu, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / s * ‖toR (y i) - (1 / (n : ℝ)) • wv‖ ≤ 1 / s * (R + m * R) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)
        _ = 1 := by rw [hs]; field_simp; ring
    have hu0 : ∑ i ∈ N, u i = 0 := by
      simp only [hu, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← hwv]
      rw [← hn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hnR.ne', one_smul,
        sub_self, smul_zero]
    obtain ⟨l, hlnd, hlN, hlpre⟩ := steinitz N u hu1 hu0
    have hlen : l.length = n := by rw [hn, ← hlN, List.toFinset_card_of_nodup hlnd]
    have hmemN : ∀ i ∈ l, i ∈ N := fun i hi => by rw [← hlN]; exact List.mem_toFinset.mpr hi
    -- prefix sums of y
    set q : ℕ → (Fin m → ℤ) := fun k => ((l.take k).map y).sum with hq
    have hlist : ∀ L : List ι, (L.map u).sum =
        (1 / s) • ((L.map (fun i => toR (y i))).sum - (L.length : ℝ) • ((1 / (n : ℝ)) • wv)) := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [ih]
        simp only [hu]
        rw [← smul_add]
        congr 1
        push_cast
        rw [add_smul, one_smul]; abel
    have hqnorm : ∀ k ≤ n, ‖toR (q k)‖ ≤ Bd := by
      intro k hk
      have hL : (l.take k).length = k := by rw [List.length_take, hlen]; omega
      have hqR : toR (q k) = s • ((l.take k).map u).sum + ((k : ℝ) * (1 / (n : ℝ))) • wv := by
        rw [hlist, hL, smul_smul, mul_one_div_cancel hspos.ne', one_smul, hq]
        simp only; rw [toR_list_sum, List.map_map]
        rw [smul_smul]; abel
      rw [hqR]
      have hkn : (k : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hnR]; exact_mod_cast hk
      have hk0 : 0 ≤ (k : ℝ) * (1 / (n : ℝ)) := by positivity
      calc ‖s • ((l.take k).map u).sum + ((k : ℝ) * (1 / (n : ℝ))) • wv‖
          ≤ s * m + 1 * (m * R) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_of_nonneg hspos.le]
              exact mul_le_mul_of_nonneg_left (hlpre k) hspos.le
            · rw [norm_smul, Real.norm_of_nonneg hk0]
              exact mul_le_mul hkn hwv_norm (norm_nonneg _) zero_le_one
        _ = Bd := by rw [hs, hBd]; push_cast; ring
    -- distinct prefix sums
    have key : ∀ k k', k < k' → k' < n + 1 → q k = q k' → False := by
      intro k k' hlt hk' hkk
      set L := (l.take k').drop k with hLdef
      have hsplit : l.take k' = l.take k ++ L := by
        rw [hLdef]
        conv_lhs => rw [← List.take_append_drop k (l.take k')]
        rw [List.take_take, min_eq_left hlt.le]
      have hLsum : (L.map y).sum = 0 := by
        have : q k' = q k + (L.map y).sum := by
          simp only [hq]; rw [hsplit, List.map_append, List.sum_append]
        rw [← hkk] at this
        exact left_eq_add.mp this |>.symm ▸ rfl
      have hLnd : L.Nodup := ((hlnd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _))
      have hLlen : 0 < L.length := by
        rw [hLdef, List.length_drop, List.length_take, hlen]; omega
      apply hnozero L.toFinset
      · intro i hi
        exact hmemN i (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_toFinset.mp hi)))
      · obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp hLlen
        exact ⟨a, List.mem_toFinset.mpr ha⟩
      · rw [List.sum_toFinset _ hLnd]; exact hLsum
    have hinj : Set.InjOn q (Finset.range (n + 1) : Set ℕ) := by
      intro k hk k' hk' hkk
      simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key k k' hlt hk' hkk
      · exact key k' k hlt hk hkk.symm
    -- count into a box
    set box := Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(Bd : ℤ)) Bd) with hbox
    have hmaps : Set.MapsTo q (Finset.range (n + 1) : Set ℕ) (box : Set (Fin m → ℤ)) := by
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      simp only [hbox, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have := abs_le_of_norm_toR_le (hqnorm k (by omega)) j
      exact abs_le.mp this
    have hcardle := Finset.card_le_card_of_injOn q hmaps hinj
    rw [Finset.card_range, hbox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Int.card_Icc] at hcardle
    have : (Bd : ℤ) + 1 - -(Bd : ℤ) = ((2 * m * (m + 2) * R + 1 : ℕ) : ℤ) := by
      rw [hBd]; push_cast; ring
    rw [this, Int.toNat_natCast] at hcardle
    omega
  -- Step 5: cost
  refine ⟨z, hzX, hzb, ?_⟩
  rw [← hval_eq]
  have hv : mval X c w' = ∑ i ∈ F, ∑ x ∈ X i, w' i x * c i x + ∑ i ∈ Fᶜ, c i (xp i) := by
    unfold mval
    rw [← Finset.sum_add_sum_compl F]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hsingle (fun i x => c i x) i (Finset.mem_compl.mp hi)
    simpa [smul_eq_mul] using this
  have hloc : ∀ i ∈ F, c i (z i) ≤ ∑ x ∈ X i, w' i x * c i x + D := by
    intro i _
    calc c i (z i) = ∑ x ∈ X i, w' i x * c i (z i) := by
            rw [← Finset.sum_mul, hw'.2 i, one_mul]
      _ ≤ ∑ x ∈ X i, w' i x * (c i x + D) := by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hD i _ (hzX i) x hx) (hw'.1 i x hx)
      _ = ∑ x ∈ X i, w' i x * c i x + D := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw'.2 i, one_mul]
  have hF : ∑ i ∈ F, c i (z i) ≤ ∑ i ∈ F, ∑ x ∈ X i, w' i x * c i x + F.card * D := by
    calc ∑ i ∈ F, c i (z i) ≤ ∑ i ∈ F, (∑ x ∈ X i, w' i x * c i x + D) := Finset.sum_le_sum hloc
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hFc : ∑ i ∈ Fᶜ, c i (z i) ≤ ∑ i ∈ Fᶜ, c i (xp i) + N.card * D := by
    have h1 : ∀ i ∈ Fᶜ, c i (z i) ≤ c i (xp i) + (if i ∈ N then D else 0) := by
      intro i hi
      by_cases hiN : i ∈ N
      · simp only [if_pos hiN]; exact hD i _ (hzX i) _ (hxpX i (hNF i hiN))
      · simp only [if_neg hiN, add_zero]
        rw [hzoff i (Finset.mem_compl.mp hi) hiN]
    calc ∑ i ∈ Fᶜ, c i (z i) ≤ ∑ i ∈ Fᶜ, (c i (xp i) + (if i ∈ N then D else 0)) :=
          Finset.sum_le_sum h1
      _ = ∑ i ∈ Fᶜ, c i (xp i) + N.card * D := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hcF : (F.card : ℝ) * D ≤ m * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD0
  have hcN : (N.card : ℝ) * D ≤ ((2 * m * (m + 2) * R + 1) ^ m : ℕ) * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNbound) hD0
  rw [← Finset.sum_add_sum_compl F]
  push_cast at hcN
  nlinarith [hF, hFc, hv, hcF, hcN]

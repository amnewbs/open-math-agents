import FormalConjectures.GreensOpenProblems.«35»

/- A certified step density for the convolution bound.
Round the previous weights to the nearest multiple of 2000 and divide by 2000.
The discrete convolution peaks at 3774419176, with total input weight 1019807.
The two kernel computations below check the normalization and bound afresh. -/
-- Shortening: @mnewlin; original proof credit retained below.

-- Problem: Ben Green's Open Problem 35 — c inf upper
-- Upstream: formal-conjectures FormalConjectures/GreensOpenProblems/35.lean:105 (declaration Green35.variants.c_inf_upper)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open scoped Convolution ENNReal

namespace OMA

def wl : List ℕ := [60587, 0, 0, 12999, 23803, 31148, 16483, 0, 14867, 0, 0, 0, 0, 0, 0, 0, 423, 2866, 0, 6507, 0, 4179, 2634, 3228, 3079, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1198, 0, 0, 2923, 0, 0, 0, 0, 0, 132, 2549, 0, 6417, 4525, 10616, 12433, 4967, 982, 682, 16195, 0, 0, 7234, 649, 0, 0, 8150, 19165, 5681, 16037, 8672, 16591, 12179, 12885, 10284, 6543, 8558, 7175, 3510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 659, 1713, 2138, 1523, 3950, 3510, 4264, 4853, 4664, 4680, 3114, 3972, 4088, 5334, 5089, 5711, 3887, 5511, 6095, 3286, 3747, 0, 0, 1070, 0, 0, 1157, 64, 0, 2336, 1943, 5571, 348, 2331, 1772, 4402, 2083, 5393, 3374, 9393, 15954, 16249, 4912, 11655, 6214, 1600, 4666, 4764, 6101, 6590, 4633, 1007, 8224, 10162, 10905, 13661, 12621, 9997, 6842, 6652, 4397, 6447, 8452, 11255, 13040, 13684, 13136, 10229, 7537, 5507, 4948, 4630, 6635, 8665, 10381, 10854, 9467, 7301, 4266, 3094, 3050, 4532, 6391, 8519, 9288, 8673, 7334, 4785, 3046, 1610, 2478, 4829, 8191, 11303, 11115, 9917, 8078, 4665, 1419, 1385, 1675, 4724, 10259, 11425, 12088, 9850, 9084]

def w (j : ℕ) : ℕ := wl.getD j 0

def S : ℕ := ∑ j ∈ Finset.range 208, w j

theorem S_eq : S = 1019807 := by decide +kernel

def dd1 (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 208, (if i + 1 ≤ m ∧ m - (i + 1) < 208 then w i * w (m - (i + 1)) else 0)

theorem dd_ok : ∀ m ∈ Finset.range 419, 2080000 * dd1 m ≤ 7549 * S ^ 2 := by
  decide +kernel

theorem collapse (i m : ℕ) :
    ∑ j ∈ Finset.range 208, (if i + j + 1 = m then w i * w j else 0)
      = if i + 1 ≤ m ∧ m - (i + 1) < 208 then w i * w (m - (i + 1)) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (m - (i + 1))]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · exact fun hn => (hn (Finset.mem_range.mpr h.2)).elim
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]

noncomputable def cc (j : ℕ) : ℝ := 208 * (w j : ℝ) / (S : ℝ)

noncomputable def ind (j : ℕ) (t : ℝ) : ℝ :=
  (Set.Icc ((j : ℝ) / 208) (((j : ℝ) + 1) / 208)).indicator (fun _ => (1 : ℝ)) t

noncomputable def gf (t : ℝ) : ℝ := ∑ j ∈ Finset.range 208, cc j * ind j t

noncomputable def Lam (d : ℝ) : ℝ := max 0 (1 / 208 - |d|)

theorem integrable_ind (j : ℕ) : Integrable (ind j) := by
  unfold ind
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1:ℝ)) (hs := measure_Icc_lt_top.ne))

theorem prod_ind (i j : ℕ) (x t : ℝ) :
    ind i t * ind j (x - t) =
      (Set.Icc (max ((i : ℝ) / 208) (x - ((j : ℝ) + 1) / 208))
        (min (((i : ℝ) + 1) / 208) (x - (j : ℝ) / 208))).indicator (fun _ => (1 : ℝ)) t := by
  simp only [ind, Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
  split_ifs <;> grind

theorem integral_prod (i j : ℕ) (x : ℝ) :
    ∫ t, ind i t * ind j (x - t) = Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 208) := by
  simp_rw [prod_ind]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  unfold Lam
  have hk : min (((i : ℝ) + 1) / 208) (x - (j : ℝ) / 208)
      - max ((i : ℝ) / 208) (x - ((j : ℝ) + 1) / 208)
      = 1 / 208 - |x - ((i : ℝ) + (j : ℝ) + 1) / 208| := by
    rw [min_def, max_def, abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  rw [hk, max_comm]

theorem integrable_prod (i j : ℕ) (x : ℝ) :
    Integrable (fun t => ind i t * ind j (x - t)) := by
  simp_rw [prod_ind]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1:ℝ)) (hs := measure_Icc_lt_top.ne))

theorem integral_ind (j : ℕ) : ∫ t, ind j t = 1 / 208 := by
  unfold ind
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  have : ((j : ℝ) + 1) / 208 - (j : ℝ) / 208 = 1 / 208 := by ring
  rw [this, max_eq_left (by norm_num)]

theorem gf_nonneg (t : ℝ) : 0 ≤ gf t := by
  unfold gf
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold cc; positivity)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) t)

theorem gf_support (t : ℝ) (ht : gf t ≠ 0) : t ∈ Set.Icc (0 : ℝ) 1 := by
  by_contra hn
  apply ht
  unfold gf
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have hj' : (j : ℝ) + 1 ≤ 208 := by exact_mod_cast hj
  unfold ind
  rw [Set.indicator_of_notMem, mul_zero]
  intro hm
  exact hn ⟨le_trans (by positivity) hm.1, hm.2.trans (by linarith)⟩

theorem gf_zero (t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) 1) : gf t = 0 := by
  by_contra h
  exact ht (gf_support t h)

theorem conv_def' (x : ℝ) : (gf ⋆ gf) x = ∫ t, gf t * gf (x - t) := by
  rw [convolution_def]
  rfl

theorem conv_nonneg (x : ℝ) : 0 ≤ (gf ⋆ gf) x := by
  rw [conv_def']
  exact integral_nonneg fun t => mul_nonneg (gf_nonneg t) (gf_nonneg _)

theorem conv_outside (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 2) : (gf ⋆ gf) x = 0 := by
  rw [conv_def']
  have hz : ∀ t, gf t * gf (x - t) = 0 := by
    intro t
    by_cases h1 : t ∈ Set.Icc (0 : ℝ) 1
    · by_cases h2 : x - t ∈ Set.Icc (0 : ℝ) 1
      · exfalso
        exact hx ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
      · rw [gf_zero (x - t) h2, mul_zero]
    · rw [gf_zero t h1, zero_mul]
  simp only [hz, integral_zero]

theorem gf_integrable : Integrable gf := by
  unfold gf
  exact integrable_finsetSum _ (fun j _ => (integrable_ind j).const_mul _)

theorem gf_integral : ∫ t, gf t = 1 := by
  unfold gf
  rw [integral_finsetSum _ (fun j _ => (integrable_ind j).const_mul _)]
  simp only [integral_const_mul, integral_ind, cc]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
  have hS : (S : ℝ) = ∑ j ∈ Finset.range 208, (w j : ℝ) := by unfold S; push_cast; rfl
  rw [← hS]
  norm_num [S_eq]

/-- The key pointwise expansion. -/
theorem conv_eq (x : ℝ) :
    (gf ⋆ gf) x = ∑ i ∈ Finset.range 208, ∑ j ∈ Finset.range 208,
      cc i * cc j * Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 208) := by
  rw [conv_def']
  have h1 : ∀ t, gf t * gf (x - t) =
      ∑ i ∈ Finset.range 208, ∑ j ∈ Finset.range 208, cc i * cc j * (ind i t * ind j (x - t)) := by
    intro t
    unfold gf
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_prod]
    · intro j _
      exact (integrable_prod i j x).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (integrable_prod i j x).const_mul _)

/-- Coefficient of the hat centred at `m/208`. -/
noncomputable def D (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 208, ∑ j ∈ Finset.range 208, if i + j + 1 = m then cc i * cc j else 0

theorem reindex (x : ℝ) :
    ∑ i ∈ Finset.range 208, ∑ j ∈ Finset.range 208,
      cc i * cc j * Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 208)
      = ∑ m ∈ Finset.range 419, D m * Lam (x - (m : ℝ) / 208) := by
  unfold D
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj; omega))]
  push_cast
  rfl

theorem partition (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    ∑ m ∈ Finset.range 419, Lam (x - (m : ℝ) / 208) = 1 / 208 := by
  let q := ⌊x * 208⌋₊
  have hq1 : (q : ℝ) ≤ x * 208 := Nat.floor_le (by positivity)
  have hq2 : x * 208 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq3 : q ≤ 416 := by
    have : (q : ℝ) ≤ 416 := by linarith
    exact_mod_cast this
  have hsub : ({q, q + 1} : Finset ℕ) ⊆ Finset.range 419 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  have hzero : ∀ m ∈ Finset.range 419, m ∉ ({q, q + 1} : Finset ℕ) →
      Lam (x - (m : ℝ) / 208) = 0 := by
    intro m _ hnm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnm
    unfold Lam
    apply max_eq_left
    rw [sub_nonpos]
    rcases lt_or_gt_of_ne hnm.1 with h | h
    · have h' : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self _)
      linarith
    · have h' : (q : ℝ) + 2 ≤ (m : ℝ) := by
        have : q + 2 ≤ m := by omega
        exact_mod_cast this
      exact le_abs.2 (Or.inr (by linarith))
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega : q ≠ q + 1)]
  unfold Lam
  push_cast
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem D_bound (m : ℕ) (hm : m ∈ Finset.range 419) : D m ≤ 157.0192 := by
  have hS0 : (S : ℝ) ≠ 0 := by rw [S_eq]; norm_num
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have hcast : (2080000 : ℝ) * ((dd1 m : ℕ) : ℝ) ≤ 7549 * (S : ℝ) ^ 2 := by
    exact_mod_cast dd_ok m hm
  have hnat : dd1 m = ∑ i ∈ Finset.range 208,
      ∑ j ∈ Finset.range 208, (if i + j + 1 = m then w i * w j else 0) := by
    unfold dd1
    apply Finset.sum_congr rfl
    intro i _
    rw [collapse]
  have hdd : ((dd1 m : ℕ) : ℝ) = ∑ i ∈ Finset.range 208,
      ∑ j ∈ Finset.range 208, (if i + j + 1 = m then (w i : ℝ) * (w j : ℝ) else 0) := by
    rw [hnat]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hD : D m = ∑ i ∈ Finset.range 208, ∑ j ∈ Finset.range 208,
      (43264 / (S : ℝ) ^ 2) * (if i + j + 1 = m then (w i : ℝ) * (w j : ℝ) else 0) := by
    unfold D
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i + j + 1 = m
    · simp only [h, if_true]
      unfold cc
      field_simp
      ring
    · simp only [h, if_false, mul_zero]
  have hD' : D m = 43264 / (S : ℝ) ^ 2 * ((dd1 m : ℕ) : ℝ) := by
    rw [hD, hdd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [hD', div_mul_eq_mul_div, div_le_iff₀ hS2]
  linarith

theorem bound_mid (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) : (gf ⋆ gf) x ≤ 7549 / 10000 := by
  rw [conv_eq, reindex]
  calc ∑ m ∈ Finset.range 419, D m * Lam (x - (m : ℝ) / 208)
      ≤ ∑ m ∈ Finset.range 419, (157.0192 : ℝ) * Lam (x - (m : ℝ) / 208) := by
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_right (D_bound m hm) (le_max_left _ _)
    _ = 157.0192 * (1 / 208) := by rw [← Finset.mul_sum, partition x h0 h2]
    _ = 7549 / 10000 := by norm_num

end OMA

open OMA

theorem OMA.main_target : Green35.c ∞ ≤ 0.7549 := by
  have hg : Green35.IsUnitIntervalDensity gf :=
    ⟨gf_integrable, gf_nonneg, fun t ht => gf_support t ht, gf_integral⟩
  unfold Green35.c
  refine le_trans (sInf_le ⟨gf, hg, rfl⟩) ?_
  rw [eLpNorm_exponent_top]
  have hC : ∀ᵐ x ∂(volume : Measure ℝ), ‖(gf ⋆ gf) x‖ ≤ 7549 / 10000 := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_of_nonneg (conv_nonneg x)]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · exact OMA.bound_mid x hx.1 hx.2
    · rw [OMA.conv_outside x hx]
      norm_num
  refine le_trans (eLpNormEssSup_le_of_ae_bound hC) ?_
  change ENNReal.ofReal (7549 / 10000) ≤ ((0.7549 : NNReal) : ℝ≥0∞)
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe,
    NNReal.coe_ofScientific]
  norm_num


theorem OMA.solution : type_of% @Green35.variants.c_inf_upper := OMA.main_target

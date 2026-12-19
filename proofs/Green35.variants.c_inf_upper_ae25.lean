import FormalConjectures.GreensOpenProblems.«35»

-- Problem: Ben Green's Open Problem 35 — c inf upper ae25
-- Upstream: formal-conjectures FormalConjectures/GreensOpenProblems/35.lean:112 (declaration Green35.variants.c_inf_upper_ae25)
-- Credit: @michielkosters (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Green35AE25

open MeasureTheory
open scoped Convolution ENNReal

set_option maxRecDepth 8192 in
private def wl : List ℕ :=
  [180171, 91636, 119100, 74630, 85163, 70900, 1775, 983, 34879, 77096, 72421, 80918,
   93642, 111808, 94757, 63188, 38057, 55741, 65551, 37963, 30521, 46103, 103535, 91664,
   79822, 55692, 109014, 123407, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7515, 5035, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5308, 16189, 11500, 4663, 1, 0, 15658,
   8677, 26527, 10883, 19729, 13553, 11822, 10148, 10463, 18782, 9018, 5657, 25780, 19298,
   28209, 27833, 17486, 15255, 4208, 2909, 395, 24559, 240, 35355, 18607, 21933, 8029,
   2956, 2622, 55, 13438, 5756, 23773, 12919, 17793, 7386, 13682, 7738, 16100, 5322, 59,
   10301, 8100, 23214, 35096, 0, 17064, 0, 704, 1360, 2810, 9725, 30176, 9389, 4593, 0, 0,
   0, 0, 44, 6834, 9406, 2628, 2351, 0, 0, 0, 1, 8974, 24694, 57970, 20468, 54751, 11800,
   28923, 14067, 33010, 19187, 186, 8, 0, 0, 47, 8560, 12063, 37726, 21889, 27956, 2721,
   17138, 10575, 840, 11494, 15398, 44956, 26534, 27638, 24206, 24101, 19479, 2701, 34,
   24162, 18863, 99, 5292, 4382, 17944, 20185, 50794, 41136, 50770, 41035, 56830, 50969,
   58008, 54586, 56033, 50471, 56850, 72226, 48820, 57227, 40753, 57474, 54862, 46354,
   59277, 42594, 62564, 31199, 30351, 37973, 48443, 28050, 33291, 21781, 19103, 8421,
   15689, 27699, 22800, 25179, 2, 6604, 200, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
   26, 1, 13465, 2806, 2133, 1, 6, 67, 25180, 13444, 28046, 5394, 0, 0, 9, 4395, 8385,
   30388, 0, 5, 0, 0, 6501, 5263, 0, 0, 0, 0, 186, 7636, 18458, 24779, 0, 37, 1948, 14355,
   17878, 15184, 6788, 19790, 24206, 3125, 1156, 921, 4121, 14176, 19670, 3069, 14917,
   23302, 17207, 4207, 2719, 5417, 12803, 0, 4605, 12267, 29, 5666, 12347, 7035, 8599,
   3404, 3746, 4147, 13, 17, 122, 8561, 11604, 1547, 5356, 18, 8607, 7235, 7545, 5170, 23,
   0, 0, 0, 0, 0, 1396, 5160, 7534, 491, 2524, 12681, 11509, 2610, 28683, 26432, 8831,
   16434, 18065, 35313, 32550, 31838, 41025, 39316, 56713, 51181, 59651, 52544, 59201,
   66726, 62631, 63182, 55504, 21018, 4293, 12147, 5346, 6881, 20249, 26845, 5436, 33264,
   34241, 31512, 44046, 40111, 37839, 45966, 48506, 26935, 27882, 26122, 27127, 38172,
   44820, 42801, 40477, 48897, 30, 0, 0, 0, 31600, 51680, 31743, 82675, 34, 46753, 38537,
   50184, 57148, 54859, 46368, 45040, 28835, 46567, 41810, 32328, 6170, 24837, 14992,
   40434, 36943, 38820, 40593, 34978, 28858, 1971, 31370, 1201, 23124, 19766, 25153,
   33995, 9016, 6328, 28366, 27190, 29502, 60426, 61912, 49634, 42617, 58018, 58182,
   54409, 41749, 27078, 4017, 32019, 28501, 33823, 23053, 14586, 8348, 5325, 30244, 21673,
   20628, 16348, 14191, 11900, 5934, 10168, 12881, 1077, 0, 14090, 32241, 30636, 34681,
   48763, 52341, 51812, 68158, 72425, 46588, 59173, 53339, 43182, 49875, 51178, 26676,
   23886, 34836, 28162, 24974, 28985, 25310, 23372, 20297, 23925, 26114, 13204, 6743,
   16792, 17125, 11776, 14098, 25078, 29664, 29187, 43243, 48548, 48527, 56766, 55283,
   44102, 52711, 62011, 48178, 37839, 37680, 26895, 28086, 37444, 26453, 8431, 11454,
   20518, 23639, 16737, 13031, 13371, 10670, 17421, 13339, 10522, 7754, 724, 9380, 17437,
   14019, 29864, 37305, 33264, 29896, 50174, 60867, 65068, 71596, 43293, 13398, 42684,
   51629, 33166, 26223, 24170, 6669, 54, 14970, 4741, 7980, 1, 30724, 9385, 14, 0, 0, 0,
   0, 0, 0, 2102, 537, 1592, 17595, 52328, 79825, 72466, 31344, 36610, 54979, 65755,
   81853, 120596]

private def M : ℕ := 600
private def S : ℕ := 12418292

set_option maxRecDepth 8192 in
private lemma wl_length : wl.length = M := by decide

set_option maxRecDepth 8192 in
private lemma wl_sum : wl.sum = S := by decide

private def addScaled (k : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | b :: bs, [] => (k * b) :: addScaled k bs []
  | b :: bs, a :: acc => (k * b + a) :: addScaled k bs acc

private def convList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs =>
      if a = 0 then 0 :: convList as bs else addScaled a bs (0 :: convList as bs)

private lemma addScaled_getD (k : ℕ) (bs acc : List ℕ) (m : ℕ) :
    (addScaled k bs acc).getD m 0 = k * bs.getD m 0 + acc.getD m 0 := by
  induction bs generalizing acc m with
  | nil => simp [addScaled]
  | cons b bs ih =>
    cases acc with
    | nil =>
      cases m with
      | zero => simp [addScaled]
      | succ m => simpa [addScaled] using ih [] m
    | cons a acc =>
      cases m with
      | zero => simp [addScaled]
      | succ m => simpa [addScaled] using ih acc m

private lemma getD_eq_zero_of_le {l : List ℕ} {m : ℕ} (hm : l.length ≤ m) :
    l.getD m 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm]

private lemma convList_getD (as bs : List ℕ) (m : ℕ) :
    (convList as bs).getD m 0 =
      ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range bs.length,
        if i + j = m then as.getD i 0 * bs.getD j 0 else 0 := by
  induction as generalizing m with
  | nil => simp [convList]
  | cons a as ih =>
    have hhead : (convList (a :: as) bs).getD m 0 =
        a * bs.getD m 0 + (0 :: convList as bs).getD m 0 := by
      by_cases ha : a = 0
      · simp [convList, ha]
      · dsimp only [convList]
        rw [if_neg ha, addScaled_getD]
    rw [hhead]
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, zero_add]
    have h0 : (∑ j ∈ Finset.range bs.length, if j = m then a * bs.getD j 0 else 0) =
        a * bs.getD m 0 := by
      by_cases hm : m < bs.length
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hj; simp [hj]
        · intro hm'; exact (hm' (Finset.mem_range.mpr hm)).elim
      · rw [Finset.sum_eq_zero]
        · rw [getD_eq_zero_of_le (Nat.le_of_not_lt hm), mul_zero]
        · intro j hj
          have hjm : j ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hj)
          simp [hjm]
    rw [h0, add_comm]
    congr 1
    cases m with
    | zero =>
      simp only [List.getD_cons_zero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp
    | succ m' =>
      simp only [List.getD_cons_succ, ih m']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff : i + 1 + j = m' + 1 ↔ i + j = m' := by omega
      simp [hiff]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dd_all_ok :
    (convList wl wl).all (fun c => decide (M * 100000 * c ≤ 75265 * S ^ 2)) = true := by
  decide +kernel

private def dd1 (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    if i + j = m then wl.getD i 0 * wl.getD j 0 else 0

private lemma dd1_bound (m : ℕ) : M * 100000 * dd1 m ≤ 75265 * S ^ 2 := by
  have hconv : dd1 m = (convList wl wl).getD m 0 := by
    unfold dd1
    rw [← wl_length]
    exact (convList_getD wl wl m).symm
  rw [hconv]
  by_cases hm : m < (convList wl wl).length
  · have hmem : (convList wl wl).getD m 0 ∈ convList wl wl := by
      have : (convList wl wl).getD m 0 = (convList wl wl)[m] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      rw [this]
      exact List.getElem_mem hm
    have hdec := List.all_eq_true.mp dd_all_ok _ hmem
    exact of_decide_eq_true hdec
  · rw [getD_eq_zero_of_le (Nat.le_of_not_lt hm), mul_zero]
    exact Nat.zero_le _

private lemma dd1_cast (k : ℕ) :
    (dd1 k : ℝ) = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if i + j = k then (wl.getD i 0 : ℝ) * (wl.getD j 0 : ℝ) else 0 := by
  unfold dd1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact Nat.cast_mul _ _
  · exact Nat.cast_zero

private lemma sum_getD_eq_sum (l : List ℕ) :
    (∑ i ∈ Finset.range l.length, l.getD i 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, List.sum_cons, ih, add_comm]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/400cd9b8abcf479146fc7125cd0b1a4e516a8873/proofs/Green35.variants.c_inf_upper.lean
-- Credit: @LordMike (step density), @mnewlin (shortening).
-- Adapt the tent partition to the 600-cell certificate above. The coefficient
-- at grid point m+1 uses list index m, and the coefficient at zero vanishes.
private def w (j : ℕ) : ℕ := wl.getD j 0

noncomputable def cc (j : ℕ) : ℝ := 600 * (w j : ℝ) / (S : ℝ)

noncomputable def ind (j : ℕ) (t : ℝ) : ℝ :=
  (Set.Icc ((j : ℝ) / 600) (((j : ℝ) + 1) / 600)).indicator (fun _ => (1 : ℝ)) t

noncomputable def gf (t : ℝ) : ℝ := ∑ j ∈ Finset.range 600, cc j * ind j t

noncomputable def Lam (d : ℝ) : ℝ := max 0 (1 / 600 - |d|)

theorem integrable_ind (j : ℕ) : Integrable (ind j) := by
  unfold ind
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1:ℝ)) (hs := measure_Icc_lt_top.ne))

theorem prod_ind (i j : ℕ) (x t : ℝ) :
    ind i t * ind j (x - t) =
      (Set.Icc (max ((i : ℝ) / 600) (x - ((j : ℝ) + 1) / 600))
        (min (((i : ℝ) + 1) / 600) (x - (j : ℝ) / 600))).indicator (fun _ => (1 : ℝ)) t := by
  simp only [ind, Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
  split_ifs <;> grind

theorem integral_prod (i j : ℕ) (x : ℝ) :
    ∫ t, ind i t * ind j (x - t) = Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 600) := by
  simp_rw [prod_ind]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  unfold Lam
  have hk : min (((i : ℝ) + 1) / 600) (x - (j : ℝ) / 600)
      - max ((i : ℝ) / 600) (x - ((j : ℝ) + 1) / 600)
      = 1 / 600 - |x - ((i : ℝ) + (j : ℝ) + 1) / 600| := by
    rw [min_def, max_def, abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  rw [hk, max_comm]

theorem integrable_prod (i j : ℕ) (x : ℝ) :
    Integrable (fun t => ind i t * ind j (x - t)) := by
  simp_rw [prod_ind]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1:ℝ)) (hs := measure_Icc_lt_top.ne))

theorem integral_ind (j : ℕ) : ∫ t, ind j t = 1 / 600 := by
  unfold ind
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  have : ((j : ℝ) + 1) / 600 - (j : ℝ) / 600 = 1 / 600 := by ring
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
  have hj' : (j : ℝ) + 1 ≤ 600 := by exact_mod_cast hj
  unfold ind
  rw [Set.indicator_of_notMem, mul_zero]
  intro hm
  exact hn ⟨(div_nonneg (Nat.cast_nonneg j) (by norm_num : (0 : ℝ) ≤ 600)).trans hm.1, hm.2.trans (by linarith)⟩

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
  have hS : (S : ℝ) = ∑ j ∈ Finset.range 600, (w j : ℝ) := by
    have h : (∑ j ∈ Finset.range 600, w j) = S := by
      change (∑ j ∈ Finset.range M, wl.getD j 0) = S
      rw [← wl_length, sum_getD_eq_sum, wl_sum]
    exact_mod_cast h.symm
  rw [← hS]
  norm_num [S]

/-- The key pointwise expansion. -/
theorem conv_eq (x : ℝ) :
    (gf ⋆ gf) x = ∑ i ∈ Finset.range 600, ∑ j ∈ Finset.range 600,
      cc i * cc j * Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 600) := by
  rw [conv_def']
  have h1 : ∀ t, gf t * gf (x - t) =
      ∑ i ∈ Finset.range 600, ∑ j ∈ Finset.range 600, cc i * cc j * (ind i t * ind j (x - t)) := by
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

/-- Coefficient of the hat centred at `m/600`. -/
noncomputable def D (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 600, ∑ j ∈ Finset.range 600, if i + j + 1 = m then cc i * cc j else 0

theorem reindex (x : ℝ) :
    ∑ i ∈ Finset.range 600, ∑ j ∈ Finset.range 600,
      cc i * cc j * Lam (x - ((i : ℝ) + (j : ℝ) + 1) / 600)
      = ∑ m ∈ Finset.range 1203, D m * Lam (x - (m : ℝ) / 600) := by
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
    ∑ m ∈ Finset.range 1203, Lam (x - (m : ℝ) / 600) = 1 / 600 := by
  let q := ⌊x * 600⌋₊
  have hq1 : (q : ℝ) ≤ x * 600 := Nat.floor_le (by positivity)
  have hq2 : x * 600 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq3 : q ≤ 1200 := by
    have : (q : ℝ) ≤ 1200 := by linarith
    exact_mod_cast this
  have hsub : ({q, q + 1} : Finset ℕ) ⊆ Finset.range 1203 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  have hzero : ∀ m ∈ Finset.range 1203, m ∉ ({q, q + 1} : Finset ℕ) →
      Lam (x - (m : ℝ) / 600) = 0 := by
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

theorem D_bound (k : ℕ) : D k ≤ 451.59 := by
  cases k with
  | zero => norm_num [D]
  | succ m =>
    have hS0 : (S : ℝ) ≠ 0 := by norm_num [S]
    have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
    have hcast : (60000000 : ℝ) * (dd1 m : ℝ) ≤ 75265 * (S : ℝ) ^ 2 := by
      have h := dd1_bound m
      change 600 * 100000 * dd1 m ≤ 75265 * S ^ 2 at h
      norm_num only [Nat.reduceMul] at h
      exact_mod_cast h
    have hD : D (m+1) = 360000 / (S : ℝ) ^ 2 * (dd1 m : ℝ) := by
      rw [dd1_cast, Finset.mul_sum]
      unfold D
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.add_right_cancel_iff]
      split_ifs
      · unfold cc w
        field_simp
        ring
      · rw [mul_zero]
    rw [hD, div_mul_eq_mul_div, div_le_iff₀ hS2]
    linarith

theorem bound_mid (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) : (gf ⋆ gf) x ≤ 75265 / 100000 := by
  rw [conv_eq, reindex]
  calc ∑ m ∈ Finset.range 1203, D m * Lam (x - (m : ℝ) / 600)
      ≤ ∑ m ∈ Finset.range 1203, (451.59 : ℝ) * Lam (x - (m : ℝ) / 600) := by
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_right (D_bound m) (le_max_left _ _)
    _ = 451.59 * (1 / 600) := by rw [← Finset.mul_sum, partition x h0 h2]
    _ = 75265 / 100000 := by norm_num

end Green35AE25

open Green35AE25 MeasureTheory
open scoped Convolution ENNReal

theorem OMA.main_target : Green35.c ∞ ≤ 0.75265 := by
  have hg : Green35.IsUnitIntervalDensity gf :=
    ⟨gf_integrable, gf_nonneg, fun t ht => gf_support t ht, gf_integral⟩
  unfold Green35.c
  refine le_trans (sInf_le ⟨gf, hg, rfl⟩) ?_
  rw [eLpNorm_exponent_top]
  have hC : ∀ᵐ x ∂(volume : Measure ℝ), ‖(gf ⋆ gf) x‖ ≤ 75265 / 100000 := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_of_nonneg (conv_nonneg x)]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · exact bound_mid x hx.1 hx.2
    · rw [conv_outside x hx]
      norm_num
  refine le_trans (eLpNormEssSup_le_of_ae_bound hC) ?_
  change ENNReal.ofReal (75265 / 100000) ≤ ((0.75265 : NNReal) : ℝ≥0∞)
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe,
    NNReal.coe_ofScientific]
  norm_num


theorem OMA.solution : type_of% @Green35.variants.c_inf_upper_ae25 := OMA.main_target

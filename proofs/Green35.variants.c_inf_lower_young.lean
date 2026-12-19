import FormalConjectures.GreensOpenProblems.«35»

/- Green's comparison. Keep the project's unit-mass argument and apply
the L∞ × L¹ product bound directly to the square of the convolution. -/

open MeasureTheory
open scoped Convolution

theorem OMA.solution : type_of% @Green35.variants.c_inf_lower_young := by
  refine le_sInf ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hi, hp, -, h1⟩ := id hf
  let g := f ⋆ f
  have hg : Integrable g := hi.integrable_convolution (.lsmul ℝ ℝ) hi
  have h0 x : 0 ≤ g x := integral_nonneg fun _ => mul_nonneg (hp _) (hp _)
  have hm : (∫⁻ x, ‖g x‖ₑ) = 1 := by
    simp_rw [Real.enorm_eq_ofReal (h0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall h0)]
    simp [g, integral_convolution (.lsmul ℝ ℝ) hi hi, h1]
  refine le_trans (b := eLpNorm g 2 ^ 2) ?_ ?_
  · gcongr; exact sInf_le ⟨f, hf, rfl⟩
  erw [← ENNReal.rpow_two, eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by simp)]
  simpa [eLpNorm_one_eq_lintegral_enorm, Pi.smul_apply, smul_eq_mul, enorm_mul,
    hm, ENNReal.rpow_two, sq] using eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 1 hg.1 g

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateLaw

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


def correlation (f : Space → ℝ) (t : ℝ) :=
  ∫ x, ∫ y, f x * f (t • x + √(1-t^2) • y) ∂standard ∂standard

def reflectPair (a b : ℝ) : (Space × Space) →ₗ[ℝ] (Space × Space) :=
  let x := LinearMap.fst ℝ Space Space
  let y := LinearMap.snd ℝ Space Space
  (a • x + b • y).prod (b • x - a • y)

variable {a b : ℝ} (unit : a^2+b^2=1)
include unit

theorem reflectPair_twice (p : Space × Space) :
    reflectPair a b (reflectPair a b p) = p := by
  ext i
  · change a*(a*p.1 i+b*p.2 i)+b*(b*p.1 i-a*p.2 i) = _
    linear_combination p.1 i * unit
  · change b*(a*p.1 i+b*p.2 i)-a*(b*p.1 i-a*p.2 i) = _
    linear_combination p.2 i * unit

private theorem haar_reflect :
    Measure.map (reflectPair a b) volume = volume := by
  have e : (reflectPair a b).comp (reflectPair a b) = LinearMap.id := by
    exact LinearMap.ext (reflectPair_twice unit)
  have d := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_id] at d
  have w : |LinearMap.det (reflectPair a b)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,pow_two,d,Real.sqrt_one]
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _
    (show LinearMap.det (reflectPair a b) ≠ 0 from fun h => by simp [h] at d),abs_inv,w,inv_one,ENNReal.ofReal_one,one_smul]

private theorem pair_weight (p : Space × Space) :
    gasMax 1 (reflectPair a b p).1 * gasMax 1 (reflectPair a b p).2 =
    gasMax 1 p.1 * gasMax 1 p.2 := by
  have n : ‖a • p.1 + b • p.2‖^2 + ‖b • p.1 - a • p.2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs]
    linear_combination (‖p.1‖^2 + ‖p.2‖^2) * unit
  simp only [gasMax,div_mul_div_comm,← Real.exp_add,neg_one_mul,← neg_add]
  rw [show ‖(reflectPair a b p).1‖^2 + ‖(reflectPair a b p).2‖^2 = _ from n]


theorem reflectPair_preserves :
    MeasurePreserving (reflectPair a b) (standard.prod standard) (standard.prod standard) := by
  have mr := (reflectPair a b).continuous_of_finiteDimensional.measurable
  have mf : Measurable (fun v : Space => ENNReal.ofReal (gasMax 1 v)) := by
    unfold gasMax; fun_prop
  refine ⟨mr,?_⟩
  unfold standard
  rw [prod_withDensity mf mf]
  ext s hs
  rw [Measure.map_apply mr hs,withDensity_apply _ (mr hs),withDensity_apply _ hs]
  have e := setLIntegral_map (μ := (volume : Measure (Space × Space))) hs
    ((mf.comp measurable_fst).mul (mf.comp measurable_snd)) mr
  rw [haar_reflect unit] at e
  simp only [Pi.mul_apply,Function.comp_apply,Measure.volume_eq_prod] at e
  rw [e]
  apply lintegral_congr
  intro p
  simp only [← ENNReal.ofReal_mul (gasMax_pos one_pos _).le,pair_weight unit]

theorem mix_preserves :
    MeasurePreserving (fun p : Space × Space => a • p.1 + b • p.2)
      (standard.prod standard) standard :=
  measurePreserving_fst.comp (reflectPair_preserves unit)

theorem mix_integral {f : Space → ℝ} (mf : Measurable f) :
    (∫ p : Space × Space, f (a • p.1 + b • p.2) ∂standard.prod standard) =
      ∫ x, f x ∂standard := by
  have h := mix_preserves unit
  rw [← integral_map h.measurable.aemeasurable mf.aestronglyMeasurable,h.map_eq]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyRay

/-! # A pointwise estimate by an integrated mixed partial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open scoped ENNReal

variable {f : Space → ℝ}

theorem cartesian (g : Space → ℝ) (c : Continuous g) (x : Space) :
    (∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ r : ℝ,
      ‖g (x + s • coordVec 0 + t • coordVec 1 + r • coordVec 2)‖ₑ) =
      ∫⁻ y, ‖g y‖ₑ := by
  obtain ⟨e,me,p⟩ := cart_equiv
  let K : BoxPoint → ℝ≥0∞ := fun q => ‖g (x + e q)‖ₑ
  have k : Measurable K :=
    (c.comp (continuous_const.add e.continuous)).measurable.eNorm
  have eq (s t r : ℝ) :
      x + s • coordVec 0 + t • coordVec 1 + r • coordVec 2 = x + e (s,t,r) := by
    rw [add_assoc,add_assoc,p]
    ext i
    fin_cases i <;> simp [coordVec]
  have q : (∫⁻ z : BoxPoint, K z) = ∫⁻ y, ‖g y‖ₑ := by
    have m : Measurable (fun y => ‖g (x+y)‖ₑ) :=
      (c.comp (continuous_const.add continuous_id)).measurable.eNorm
    exact (me.lintegral_comp m).trans (lintegral_add_left_eq_self (fun y => ‖g y‖ₑ) x)
  rw [←q]
  change _ = ∫⁻ z, K z ∂(volume.prod (volume.prod volume))
  rw [lintegral_prod K k.aemeasurable]
  apply lintegral_congr
  intro s
  have ks : Measurable (fun y => K (s,y)) := k.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ ks.aemeasurable]
  simp_rw [eq]
  rfl

theorem mixed (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (x : Space) :
    ‖f x‖ ≤ ∫ y, ‖D [2,1,0] f y‖ := by
  have t := (smooth_D [2,1,0] c).continuous
  have b := t.integrable_of_hasCompactSupport (D_compact [2,1,0] k) (μ:=volume)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp
  rw [ofReal_integral_norm_eq_lintegral_eNorm b,←cartesian _ t x]
  rw [Real.norm_eq_abs,←Real.eNorm_eq_ofReal_abs]
  refine (ray 0 x c k).trans (lintegral_mono fun s => ?_)
  refine (ray 1 _ (smooth_D [0] c) (D_compact [0] k)).trans (lintegral_mono fun t => ?_)
  exact ray 2 _ (smooth_D [1,0] c) (D_compact [1,0] k)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

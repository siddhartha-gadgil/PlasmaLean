/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeDensity

/-! # Uniform M7 bound in the sense of densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry

/-- The radial wave kernel paired against a nonnegative time test. -/
def wave (F : Plane → Space) (S : ℝ) (X : Space) (φ : ℝ → ENNReal) : ENNReal :=
  ∫⁻ y in Ioc 0 (S^2), ENNReal.ofReal (√y)⁻¹ * φ (√y) ∂squared F X

theorem change (S : ℝ) (p : 0 ≤ S) (φ : ℝ → ENNReal) :
    (∫⁻ y in Ioc 0 (S^2), ENNReal.ofReal (√y)⁻¹ * φ (√y)) =
      2 * ∫⁻ t in Ioc 0 S, φ t := by
  have e : Ioc 0 (S^2) = (fun x : ℝ => x^2) '' Ioc 0 S := by
    ext y
    constructor
    · intro h
      exact ⟨√y,⟨Real.sqrt_pos.mpr h.1,(Real.sqrt_le_iff.mpr ⟨p,h.2⟩)⟩,Real.sq_sqrt h.1.le⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨sq_pos_of_pos h.1,pow_le_pow_left₀ h.1.le h.2 2⟩
  have d : ∀ x ∈ Ioc 0 S, HasDerivWithinAt (fun x : ℝ => x^2) (2*x) (Ioc 0 S) x := by
    intro x _
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).pow 2).hasDerivWithinAt (s := Ioc 0 S)
  have m : MonotoneOn (fun x : ℝ => x^2) (Ioc 0 S) :=
    fun _ hx _ _ xy => pow_le_pow_left₀ hx.1.le xy 2
  rw [e,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc d m,
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.sqrt_sq hx.1.le,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hx.1.le),
    mul_inv_cancel_right₀ hx.1.ne']
  norm_num

/-- M7 in tested form, simultaneously for all observation points. -/
def M7 (F : Plane → Space) (S : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (X : Space) (φ : ℝ → ENNReal),
    wave (L • F) S X φ ≤ ENNReal.ofReal C * ∫⁻ t in Ioc 0 S, φ t

theorem AreaDensity.m7 {F : Plane → Space} {S : ℝ} (h : AreaDensity F S)
    (c : ContDiff ℝ 2 F) (p : 0 ≤ S) : M7 F S := by
  obtain ⟨C,hC,ev⟩ := h.dominate c
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [ev] with L hL X φ
  have g := Measure.restrict_mono (s := Ioc 0 (S^2)) (s' := Ioc 0 (S^2)) Subset.rfl (hL X)
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Iic_self,
    Measure.restrict_smul] at g
  unfold wave
  refine (lintegral_mono' g le_rfl).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul,change S p φ,ENNReal.ofReal_mul hC,mul_assoc]
  norm_num

theorem wall_m7 {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ} (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (S : ℝ) (p : 0 ≤ S) :
    M7 (torusMap v.R v.z) S ∧ M7 (torusMap v.S v.w) S := by
  have a := wall u S
  refine ⟨a.1.m7 ?_ p, a.2.m7 ?_ p⟩
  · rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  rw [← u.last]
  exact (u.reg.point_smooth o).of_le (by norm_num)

/-- Evaluate the pushed wave pairing directly on a physical angular cell. -/
theorem wave_cell {F : Plane → Space} (c : ContDiff ℝ 2 F) (S : ℝ) (X : Space)
    {φ : ℝ → ENNReal} (m : Measurable φ) :
    wave F S X φ = ∫⁻ z in band F X 0 (S^2), ENNReal.ofReal (faceJac F z) *
      (ENNReal.ofReal ‖F z - X‖⁻¹ * φ ‖F z - X‖) ∂cellMeasure := by
  have cf := c.continuous
  have g : Measurable (fun z => ‖F z-X‖^2) := by fun_prop
  have k : Measurable (fun y : ℝ => ENNReal.ofReal (√y)⁻¹ * φ (√y)) := by fun_prop
  rw [wave,squared,setLIntegral_map measurableSet_Ioc k g,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (continuous_area c).measurable.ennreal_ofReal (show Measurable (fun z => ENNReal.ofReal (√(‖F z-X‖^2))⁻¹ * φ (√(‖F z-X‖^2))) from k.comp g) (g measurableSet_Ioc)]
  simp only [Pi.mul_apply,Real.sqrt_sq (norm_nonneg _)]
  rfl

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchPeriod

/-! # Actual physical phase stress and weak equilibrium at release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI
variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol)

/-- The physical momentum flux of the five charged populations in pascals.
The sixth slot is electrically neutral and absent from this observable. -/
def physicalStress (t : ℝ) (X Y z : Space) : ℝ :=
  let u := r.phase (t/a^2) ((a^2)⁻¹ • z)
  (10^20/a^2 * Fusion.keV) * (component 0 u X Y + component 1 u X Y + component 3 u X Y +
    component 2 u X Y + component 4 u X Y)

theorem physical_stress_eq (t : ℝ) (X Y z : Space) :
    physicalStress r t X Y z = (a^2)⁻¹ * r.stressSI (t/a^2) X Y ((a^2)⁻¹ • z) := by
  unfold physicalStress MeteredRun.phase Operation.restore stressSI charged pressureUnit Spatial.back
  ring

def physicalFlux (t : ℝ) (X Y z : Space) : ℝ :=
  physicalStress r t X Y z +
    fieldFlux Gyro.epsVac X Y (DiluteMaxwell.electric a r t z) +
    fieldFlux (permeability Gyro.epsVac)⁻¹ X Y (DiluteMaxwell.magnetic a r t z)

theorem physical_flux_eq (t : ℝ) (X Y z : Space) :
    physicalFlux r t X Y z = (a^2)⁻¹ * r.fluxSI (t/a^2) X Y ((a^2)⁻¹ • z) := by
  rw [physicalFlux,physical_stress_eq,fluxSI,LaunchSI.permeability_eq]
  simp only [DiluteMaxwell.electric,DiluteMaxwell.magnetic,DiluteMaxwell.rescale,
    fieldFlux,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,mul_inv_rev]
  ring

/-- Equality on almost every physical point, simultaneously in both
directions, including the initial perturbations allowed by the record. -/
theorem release_pressure (ha : 0 < a) :
    ∀ᵐ z, ∀ X Y, physicalStress r 0 X Y z = d.launchPressure a Λ z * ⟪X,Y⟫ := by
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero (pow_pos ha 2).ne')
  filter_upwards [m.ae r.stress_initial] with z hz X Y
  rw [physical_stress_eq,zero_div,hz X Y,equilibriumStress,back_eq,launchPressure,
    Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_assoc]

/-- The physical measured stress satisfies weak force balance in the
vessel at launch. This does not depend on selecting pointwise traces. -/
theorem physical_balance (ha : 0 < a) (pl : 0 < Λ) (X : Space) (ψ : Space → ℝ)
    (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (h : tsupport ψ ⊆ DiluteMaxwell.vessel a Λ d.W) :
    let D := DiluteMaxwell.vessel a Λ d.W
    IntegrableOn (fun z => physicalFlux r 0 X (_root_.gradient ψ z) z) D ∧
      (∫ z in D, physicalFlux r 0 X (_root_.gradient ψ z) z) = 0 := by
  intro D
  let F (z : Space) := row (permeability Gyro.epsVac)
    (d.launchPressure a Λ z) X (d.launchField a Λ z)
  have md : MeasurableSet D := by
    unfold D
    rw [vessel_eq]
    exact d.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (size a Λ))
      by unfold Dilation.back; fun_prop)
  have eq : (fun z => physicalFlux r 0 X (_root_.gradient ψ z) z) =ᵐ[volume.restrict D]
      fun z => fderiv ℝ ψ z (F z) := by
    filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (release_ae ha r),
      ae_restrict_of_ae (release_pressure r ha)] with z hz e f
    rw [physicalFlux,f,(e hz).1,(e hz).2,fieldFlux_zero,add_zero,fieldFlux_row]
    exact inner_gradient_left
  have a : Integrable (fun z => fderiv ℝ ψ z (F z)) ∧ (∫ z, fderiv ℝ ψ z (F z)) = 0 :=
    (d.launch_balance ha pl).1.2 X ψ c k h
  refine ⟨a.1.integrableOn.congr_fun_ae eq.symm,(integral_congr_ae eq).trans ?_⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans a.2
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ (mt (@h z) hz)]
  rfl

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

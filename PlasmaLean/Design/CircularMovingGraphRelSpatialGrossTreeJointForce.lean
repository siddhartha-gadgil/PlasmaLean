/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLower

/-! # The measured Lorentz law also controls larger momentum balls -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


/-- The continuous acceleration at any fixed pair of space and time
coordinates obeys the same bound everywhere on the open thermal ball. -/
theorem force_on (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) {p : Space}
    (h : ‖p‖ < (y.u i).R) : ‖(y.u i).A t x p‖ ≤ (y.u i).M := by
  have c : Continuous fun p => ‖(y.u i).A t x p‖ := by
    simp_rw [y.acceleration,SI.force]
    have cc : Continuous fun p => cross (SI.speed i p) (y.B t x) :=
      continuous_cross.comp ((SI.speed_smooth i).continuous.prodMk continuous_const)
    exact ((continuous_const (y := SI.light / Fusion.keV * SI.charge i)).smul
      ((continuous_const (y := y.E t x)).add cc)).norm
  have a : (fun p => min ‖(y.u i).A t x p‖ (y.u i).M) =ᵐ[PhaseMoment.cap (y.u i).R]
      fun p => ‖(y.u i).A t x p‖ :=
    ((y.u i).bd t x).mono (fun _ z => min_eq_left z.2.2)
  exact min_eq_left_iff.mp ((Measure.eqOn_open_of_ae_eq a isOpen_ball
    (c.min continuous_const).continuousOn c.continuousOn) (mem_ball_zero_iff.mpr h))

/-- Radial rescaling of a massive particle's velocity is bounded,
including at zero momentum. -/
theorem speed_stretch (i : Fin 4) (p : Space) {c : ℝ} (k : 0 < c) (h : c ≤ 1) :
    ∃ u ∈ Icc 0 c⁻¹, SI.speed i p = u • SI.speed i (c • p) := by
  let m := masses i.castSucc.castSucc
  have d : 0 < m := masses_pos _
  have a := Collision.H_pos d p
  have b := Collision.H_pos d (c • p)
  refine ⟨Collision.H m (c • p) / (c * Collision.H m p),⟨by positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ k.ne',one_mul]
    apply Real.sqrt_le_sqrt
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_smul,Real.norm_of_nonneg k.le]
      exact mul_le_of_le_one_left (norm_nonneg _) h) _) _
  · rw [si_speed,si_speed]
    change SI.light • ((Collision.H m p)⁻¹ • p) = _ •
      (SI.light • ((Collision.H m (c • p))⁻¹ • (c • p)))
    simp only [smul_smul]
    congr 1
    field_simp

/-- The Lorentz term is affine in velocity. -/
theorem force_stretch (y : SI.System W) (i : Fin 4) (t : ℝ) (x p v : Space)
    {u : ℝ} (h : SI.speed i p = u • SI.speed i v) :
    (y.u i).A t x p = (y.u i).A t x 0 +
      u • ((y.u i).A t x v - (y.u i).A t x 0) := by
  have z : SI.speed i 0 = 0 := by simp [si_speed,Average.V]
  have zz : cross 0 (y.B t x) = 0 := by rw [← crossBilinear_apply,map_zero]; rfl
  simp only [y.acceleration,SI.force,h,z,zz,add_zero,smul_add,add_sub_cancel_left]
  simp only [← crossBilinear_apply,map_smul,smul_apply]
  rw [smul_comm u]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

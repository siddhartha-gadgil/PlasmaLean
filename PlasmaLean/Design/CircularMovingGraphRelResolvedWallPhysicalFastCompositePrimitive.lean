/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeEnvelope

/-! # Integrated size of the angular initial layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

theorem wave_continuous (η : ℝ) : Continuous (wave η) := by unfold wave; fun_prop

theorem wave_primitive (p : 0 < η) (h : 0 ≤ s) :
    (∫ t in Ioc (0:ℝ) s, wave η t) =
      s*η + η^2/2 * (1-Real.exp (-(2*(η^2)⁻¹)*s)) := by
  let a := -(2*(η^2)⁻¹)
  let F := fun t : ℝ => t*η-η^2/2*Real.exp (a*t)
  have j (t : ℝ) : HasDerivAt F (wave η t) t := by
    have g := ((hasDerivAt_id' t).mul_const η).sub
      ((((hasDerivAt_id' t).const_mul a).exp).const_mul (η^2/2))
    convert g using 1
    unfold wave a
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => j t)
      ((wave_continuous η).intervalIntegrable ..)]
  unfold F a
  rw [mul_zero,Real.exp_zero]
  ring

theorem wave_price (e : η ∈ Ioc (0:ℝ) 1) (h : s ∈ Icc (0:ℝ) 10) :
    (∫ t in Ioc (0:ℝ) s, wave η t) ≤ 10.5*η := by
  rw [wave_primitive e.1 h.1]
  nlinarith only [mul_le_mul_of_nonneg_right h.2 e.1.le,
    mul_le_mul_of_nonneg_left e.2 e.1.le,
    mul_nonneg (sq_nonneg η) (Real.exp_pos (-(2*(η^2)⁻¹)*s)).le]

theorem wave_square (e : η ∈ Ioc (0:ℝ) 1) (h : s ∈ Icc (0:ℝ) 10) :
    (∫ t in Ioc (0:ℝ) s, (wave η t)^2) ≤ 21 * η^2 := by
  have v : IntegrableOn (wave η) (Icc (0:ℝ) s) := (wave_continuous η).integrableOn_Icc
  have b := v.mono_set Ioc_subset_Icc_self
  let A := fun _ : ℝ => 2*η^2 - 2*η
  have j : IntegrableOn A (Ioc (0:ℝ) s) := integrableOn_const measure_Ioc_lt_top.ne
  have b₂ : IntegrableOn (fun t => wave η t ^2) (Icc (0:ℝ) s) := ((wave_continuous η).pow 2).integrableOn_Icc
  refine (integral_mono_ae (b₂.mono_set Ioc_subset_Icc_self) (j.add (b.const_mul 2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
    let z := Real.exp (-(2*(η^2)⁻¹)*t)
    have a : z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) u.1.le)
    have c : 0 ≤ z := (Real.exp_pos _).le
    change (η+z)^2 ≤ (2*η^2-2*η)+2*(η+z)
    nlinarith only [sq_nonneg (η-z),mul_le_mul_of_nonneg_left a c]
  simp only [Pi.add_apply]
  rw [integral_add j (b.const_mul 2),integral_const_mul,wave_primitive e.1 h.1]
  unfold A
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h.1,sub_zero,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right h.2 (sq_nonneg η),
    mul_nonneg (sq_nonneg η) (Real.exp_pos (-(2*(η^2)⁻¹)*s)).le]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

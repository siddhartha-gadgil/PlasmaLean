/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitGate

/-! # The total spatial variation of each inner radial approximation -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

def radial (ρ : ℝ) (n : ℕ) (s : ℝ) := slope ρ n s * s

theorem radial_cont (ρ : ℝ) (n : ℕ) : Continuous (radial ρ n) :=
  (slope_cont ρ n).mul continuous_id

theorem radial_nonneg (ρ : ℝ) (n : ℕ) (e : 0 ≤ t) : 0 ≤ radial ρ n t :=
  mul_nonneg (slope_nonneg _ _ _) e

theorem radial_zero (p : 0 ≤ ρ) (h : ρ ≤ t) : radial ρ n t = 0 := by
  rw [radial,slope_zero p h,zero_mul]

theorem radial_unit (p : 0 < ρ) (n : ℕ) :
    (∫ t in Ioc (0:ℝ) ρ, radial ρ n t) ≤ 1 := by
  rw [← intervalIntegral.integral_of_le p.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := radial ρ n)
    (fun x _ => gate_derivative ρ n x) ((radial_cont ρ n).intervalIntegrable _ _)]
  have i : 0 ≤ gate ρ n (0^2) := Real.smoothTransition.nonneg _
  exact (sub_le_self _ i).trans (Real.smoothTransition.le_one _)

theorem radial_bound (p : 0 < ρ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^2 * radial ρ n t) ≤ ρ^2 := by
  have i : (∫ t in Iic ρ, t^2 * radial ρ n t ∂volume.restrict (Ioi 0)) =
      ∫ t in Ioi (0:ℝ), t^2 * radial ρ n t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t h => by rw [radial_zero p.le (le_of_not_ge h),mul_zero])
  rw [← i,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  have k : IntegrableOn (radial ρ n) (Ioc (0:ℝ) ρ) :=
    ((radial_cont ρ n).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun t => t^2 * radial ρ n t) (Ioc (0:ℝ) ρ) :=
    (((continuous_id.pow 2).mul (radial_cont ρ n)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (setIntegral_mono_on j (Integrable.const_mul k (ρ^2)) measurableSet_Ioc
    (fun t ht => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 2)
      (radial_nonneg _ _ ht.1.le))).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (radial_unit p n)

theorem shell_mass (U : Space) (p : 0 < ρ) (n : ℕ) :
    (∫ x : Space, radial ρ n ‖x-U‖) ≤ 4*Real.pi*ρ^2 := by
  rw [integral_sub_right_eq_self (fun x : Space => radial ρ n ‖x‖),
    integral_fun_norm_addHaar volume (radial ρ n),finrank_euclideanSpace_fin,
    Gross.ball_volume _ zero_le_one]
  norm_num [smul_eq_mul,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (radial_bound p n) Real.pi_pos.le]

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

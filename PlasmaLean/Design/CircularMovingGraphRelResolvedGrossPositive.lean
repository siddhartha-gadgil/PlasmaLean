/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossTransfer

/-! # Strictly positive transport despite zero signed flux -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Real

theorem heated {p : Space} (j : Fin 4) (i : p ≠ 0) : 0 < SI.kinetic j p := by
  have a := SI.rest_pos j
  rw [SI.kinetic,Capped.labWeight,Capped.shellEnergy]
  refine mul_pos (by norm_num [Fusion.keV]) (sub_pos.mpr ?_)
  exact (le_sqrt_of_sq_le (by linarith [sq_nonneg ‖p‖] :
    SI.rest j ^ 2 ≤ SI.rest j ^ 2 + ‖p‖ ^ 2)).lt_of_ne (fun e => by
      have h := Real.sq_sqrt (show 0 ≤ SI.rest j ^ 2 + ‖p‖ ^ 2 by positivity)
      rw [← e] at h
      linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr i)])

theorem positive_heat (c : ContDiff ℝ 2 X) {i : Fin 4}
    (n : 0 < Gross.amount x X i (fun _ => 1) I) :
    0 < Gross.energy x X I := by
  have a (φ : Space → ℝ) (j : Continuous φ) :
      0 < Gross.amount x X i φ I ↔
      0 < (volume : Measure Gross.Sample) (Function.support (Gross.integrand x X i φ) ∩ Gross.window I) :=
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (Gross.nonneg _ _ _ _))
      (Gross.integrable _ _ _ _ c j measurableSet_Icc)
  refine Finset.sum_pos' (fun _ _ => Gross.amount_nonneg ..) ⟨i,Finset.mem_univ _,?_⟩
  apply (a _ (SI.smooth i).continuous).mpr
  refine ((a _ continuous_const).mp n).trans_le (measure_mono (inter_subset_inter_left _ ?_))
  intro p m
  change Gross.integrand x X i (fun _ => 1) p ≠ 0 at m
  have q : p.2.2 ≠ 0 := by
    intro z
    simp [Gross.integrand,z,SI.speed,Capped.speedField] at m
  rw [Function.mem_support,Gross.integrand]
  rw [Gross.integrand,abs_one,one_mul] at m
  exact mul_ne_zero (left_ne_zero_of_mul m) (mul_ne_zero
    (abs_pos.mpr (heated i q).ne').ne' (right_ne_zero_of_mul m))

theorem round_positive (x : Zone v.a c 1) (u : Space) (p : 0 < ρ) (i : PulseSpecies) :
    0 < Gross.amount x (Gross.sphereChart u ρ) (position i) (fun _ => 1) I := by
  have m : π ∈ Ioo (0:ℝ) (2*π) := ⟨pi_pos,by linarith [pi_pos]⟩
  rw [Gross.sphereChart,Gross.amount_resize]
  exact mul_pos (sq_pos_of_pos p) (Gross.chart_positive x _ Gross.sphere_smooth
    _ (show (π,π) ∈ _ from ⟨m,m⟩) Gross.sphere_normal i)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

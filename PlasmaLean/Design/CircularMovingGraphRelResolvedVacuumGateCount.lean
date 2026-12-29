/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateLimit

/-! # The phase-space activation vanishes close to the exterior boundary -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular


open Rel.Transfer Rel.Kernel.Local.Reaction

theorem small_integral {f : Space → ℝ} {a R : ℝ}
    (m : ∀ᵐ z, f z ∈ Icc (0:ℝ) a ∧ (f z ≠ 0 → ‖z‖ ≤ R)) :
    ∫ z, f z ≤ volume.real (closedBall (0:Space) R) * a := by
  let A := closedBall (0:Space) R
  have o : Integrable (A.indicator (fun _ => a)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have i : ∀ᵐ z, f z ≤ A.indicator (fun _ => a) z := by
    filter_upwards [m] with z h
    by_cases k : z ∈ A
    · rw [indicator_of_mem k]
      exact h.1.2
    rw [indicator_of_notMem k]
    exact le_of_eq (by by_contra q; exact k (mem_closedBall_zero_iff.mpr (h.2 q)))
  refine (integral_mono_of_nonneg (f:=f) ?_ o i).trans_eq ?_
  · filter_upwards [m] with z q
    exact q.1.1
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

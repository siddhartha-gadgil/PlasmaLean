/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressNorm

/-! # A fixed signed stress margin for every balanced launch, including the vacuum edge -/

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

namespace Resolved.Onset
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}

open Pulse Pulse.Spatial Angular LaunchStress
open Velocity

variable {b : Family J x (chargeUnit ε) M 10}
  (d : BalancedPulse b W S w Λ L F hi rate)

include d in
/-- No scale separation is used. The small parameter is the fractional
occupation of the smoothing kernel, independent of the size of the device. -/
theorem vacuum_stress {e : Space} (n : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ z,
      fraction w (expand Λ (outsideRegion v)) z ≤ δ →
      ‖pRow Y e z‖ ≤ C * gasFraction v w Λ z ∧
      ‖Velocity.stress (calibrated x) Y e z‖ ≤ C * gasFraction v w Λ z ∧
      a * gasFraction v w Λ z ≤ ⟪Velocity.stress (calibrated x) Y e z -
        ZB (calibrated x) (Y.scale z) • pRow Y e z,e⟫ := by
  intro Y
  obtain ⟨C,p,h⟩ := row_norm_bound d n
  obtain ⟨δ,w₀,k⟩ := ShapeBound.margins x v.sharp
  refine ⟨C,p,0.000432,by norm_num,δ,w₀,?_⟩
  intro z t
  obtain ⟨a,b⟩ := h z
  refine ⟨a,b,?_⟩
  have r : 0 ≤ gasFraction v w Λ z :=
    (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  rcases r.eq_or_lt with h | h
  · rw [← h,mul_zero] at a b ⊢
    rw [norm_le_zero_iff.mp a,norm_le_zero_iff.mp b,smul_zero,sub_self,inner_zero_left]
  rw [response_projection _ _ n]
  have u := launch_trace_lower d z
  have j := (d.profile.data.prepared z).physical
  have i := (initial_scale d z).1
  obtain ⟨m,g⟩ := k _ ⟨h,t⟩
  apply le_trans _ (ShapeBound.margin ((by positivity : 0 ≤ 14.4 * gasFraction v w Λ z).trans u)
    (ShapeBound.lower j i n) (ShapeBound.upper j i n) m g)
  linarith only [u]

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

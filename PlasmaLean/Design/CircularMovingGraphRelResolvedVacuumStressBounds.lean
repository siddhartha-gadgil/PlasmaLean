/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressGap
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularVirial

/-! # Uniform row estimates up to and including vacuum -/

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
theorem pRow_eq (e : Space) :
    pRow (J.state w Λ (S (w/Λ))) e =
      stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e :=
  funext fun z => by
    rw [pRow,pressure_identification _ _ d.length]
    exact ((physical_moments d.profile.data d.width d.length d.stress z).2.2.2 e).symm

include d in
theorem launch_trace_lower (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    14.4 * gasFraction v w Λ z ≤ Y.pressure z + thirdTrace (Y.stress z) := by
  intro Y
  have k := d.initial.lower z
  have r : ∀ e, particleRow (fun p => launch x (chargeUnit ε) Y (z,p)) e =
      Y.pressure z • e + Y.stress z e :=
    fun e => (congrFun (pRow_eq d e) z).symm
  rw [trace_identity r] at k
  unfold gasFraction
  linarith only [k]

include d in
theorem row_data_bound {e : Space} (h : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∀ z, let θ := gasFraction v w Λ z
      |Y.pressure z| ≤ C*θ ∧ |thirdTrace (Y.stress z)| ≤ C*θ ∧ ‖Y.stress z e‖ ≤ C*θ := by
  intro Y
  obtain ⟨B,p,k⟩ := pressure_bounds J
  let m := |M * (w/Λ)|
  have g : 0 ≤ m := abs_nonneg _
  refine ⟨(1+m)*B,by positivity,?_⟩
  intro z θ
  have a : Y.pressure z ∈ Icc 0 (B*θ) := k d.width Λ z
  have y : ∀ x : Space, |⟪Y.stress z x,x⟫| ≤ m * Y.pressure z * ‖x‖^2 :=
    fun x => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self (M*(w/Λ))) a.1) (sq_nonneg _))
      dsimp only [Y]
      rw [pressure_identification _ _ d.length]
      exact d.stress.bound (Λ⁻¹ • z) x
  have t : (1+m)*Y.pressure z ≤ (1+m)*B*θ := by
    rw [mul_assoc _ B]
    exact mul_le_mul_of_nonneg_left a.2 (by positivity)
  have n := norm_of_diag (initial_symm d z) y e
  rw [h,mul_one] at n
  rw [abs_of_nonneg a.1]
  exact ⟨by linarith [a.1,mul_nonneg g a.1],(trace_bound y).trans (by linarith [a.1]),
    n.trans (by linarith [a.1])⟩

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

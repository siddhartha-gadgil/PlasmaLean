/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetStrong

/-! # Velocity moments under an integrable momentum majorant -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

theorem velocity_limit {g : ℝ → Space → Species.Momentum → Fiber} {b : Species.Momentum → ℝ}
    (m : ∀ t : ℝ, Measurable (Function.uncurry (g t)))
    (a : Integrable b Species.μ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x p, ‖g t x p‖ ≤ b p)
    (k : ∀ t x p, R < ‖x‖ → g t x p = 0)
    (u : ∀ x p, Tendsto (fun t => g t x p) (𝓝[>] 0) (𝓝 (g 0 x p))) :
    ∃ U : ℝ → MaxwellGroup.State,
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x, U t x = ∫ p, g t x p ∂Species.μ) ∧
      Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := by
  have bnd := memLp_indicator_const 2 (μ:=volume) (s:=closedBall (0:Space) R)
    measurableSet_closedBall.nullMeasurableSet (∫ p, b p ∂Species.μ)
    (Or.inr measure_closedBall_lt_top.ne)
  apply moment_limit (g:=fun t x => ∫ p, g t x p ∂Species.μ) _ bnd
  · intro t pt x
    by_cases j : x ∈ closedBall (0:Space) R
    · rw [indicator_of_mem j]
      exact norm_integral_le_of_norm_le a (ae_of_all _ (h _ pt x))
    rw [indicator_of_notMem j]
    have y : R < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr j)
    simp only [fun p => k t x p y,integral_zero,norm_zero,le_refl]
  · intro x
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun t => (m t).of_uncurry_left.aestronglyMeasurable)
      ?_ a (ae_of_all _ (u x))
    filter_upwards [self_mem_nhdsWithin] with t p
    exact ae_of_all _ (h t (le_of_lt p) x)
  exact fun t _ => AEStronglyMeasurable.integral_prod_right'
    (f:=Function.uncurry (g t)) (m t).aestronglyMeasurable

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

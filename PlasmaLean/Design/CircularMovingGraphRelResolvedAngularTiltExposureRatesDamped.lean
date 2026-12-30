/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDampedStrong

/-! # The forced current has an exponential tail for every fixed limiting ratio vector -/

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

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Rates

variable (a : Rates)

theorem attenuation_bound {c : ℝ} (l : a.Lower L c) (p : 0 ≤ s) (X : PhaseHilbert) :
    ‖a.attenuation L s X‖ ≤ Real.exp (-c*s)*‖X‖ := by
  have e : a.attenuation L s X = (a.decay l p).transform X :=
    Lp.ext ((a.attenuation_ae L X p).trans ((a.decay l p).ae X).symm)
  rw [e]
  exact (a.decay l p).bound X

theorem fast_bound {c : ℝ} (l : a.Lower L c) (p : 0 ≤ s) (q : ℝ) :
    ‖a.fast q L s‖ ≤ ‖current q L‖ * Real.exp (-c*s) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  refine ((current q L).le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.attenuation_bound l p X) (norm_nonneg _)

theorem damped (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ c A B, Damped (a.fast (chargeUnit ε) L) (source d₀) (finalSource d₀) c A B := by
  obtain ⟨B,p,h⟩ := source_decay d₀
  obtain ⟨c,g⟩ := a.lower L
  refine ⟨c,‖current (chargeUnit ε) L‖,B,g.1,norm_nonneg _,p,source_cont d₀,
    a.fast_cont _ _,?_,fun _ k => a.fast_bound g k _⟩
  intro t k
  refine (h _ k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) p)
  exact mul_le_mul_of_nonneg_right (neg_le_neg g.2.1) k

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

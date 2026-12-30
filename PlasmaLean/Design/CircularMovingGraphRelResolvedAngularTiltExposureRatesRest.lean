/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesOperators

/-! # Angular response for a tritium species frozen at release -/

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
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

/-- When the tritium rate is sublinear in the observation clock, its
release state is unchanged and its full dipole belongs in the slow map. -/
def restSlowMask (z : Species.Momentum) :=
  if z.1 = 1 then 1 else a.slowMask z

def restRateMask (L s : ℝ) (z : Species.Momentum) :=
  if z.1 = 1 then 0 else a.rateMask L s z

theorem rest_slow_mask : Mask a.restSlowMask 1 := by
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const a.slow_mask.meas,fun z => ?_⟩
  unfold restSlowMask
  split
  · simp
  exact a.slow_mask.bd z

theorem rest_rate_mask (L : ℝ) (p : 0 ≤ s) : Mask (a.restRateMask L s) 1 := by
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (a.rate_mask L p).meas,fun z => ?_⟩
  unfold restRateMask
  split
  · simp
  exact (a.rate_mask L p).bd z

def restSlow (q L : ℝ) := (current q L).comp a.rest_slow_mask.transform

def restFast (q L s : ℝ) := (current q L).comp
  (a.rest_rate_mask L (le_max_left (0:ℝ) s)).transform

theorem restSlow_eq (q L : ℝ) (X : PhaseHilbert) :
    a.restSlow q L X = read q L a.restSlowMask X := a.rest_slow_mask.read q L X

theorem restFast_eq (q L : ℝ) (u : 0 ≤ s) (X : PhaseHilbert) :
    a.restFast q L s X = read q L (a.restRateMask L s) X := by
  refine ((a.rest_rate_mask L (le_max_left (0:ℝ) s)).read q L X).trans ?_
  rw [max_eq_right u]

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

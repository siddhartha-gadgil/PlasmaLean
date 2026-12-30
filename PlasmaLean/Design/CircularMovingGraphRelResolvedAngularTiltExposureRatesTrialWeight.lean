/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialCancel

/-! # Bounded annular attenuation with an arbitrary set of lost species -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Rates
variable {a : Rates} {Y : ℝ → Species.Phase → ℝ} {r : ℝ}

variable (a)

def keepMask (j : Fin 6) : ℝ := if j ∈ a.lost then 0 else 1

def trialDecay (r : ℝ) (y : Species.Momentum) : ℝ :=
  2 * a.k y.1 / (max r ‖y.2‖)^3

def tilt (r t : ℝ) (y : Species.Momentum) :=
  a.keepMask y.1 * Real.exp (-a.trialDecay r y * t)

def tilted (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  a.tilt r (s-u) z.2 * X u z

def change (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  a.tilt r (s-u) z.2 * (deriv (fun t => X t z) u + a.trialDecay r z.2 * X u z)

theorem decay_cont (p : 0 < r) : Continuous (a.trialDecay r) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun x : Space => 2 * a.k i / (max r ‖x‖)^3)
  exact continuous_const.div (continuous_const.max continuous_id.norm |>.pow 3)
    (fun x => (pow_pos (p.trans_le (le_max_left ..)) _).ne')

theorem scaled_cont (p : 0 < r) (s : ℝ) :
    Continuous (fun l : ℝ × Species.Phase => a.tilt r (s-l.1) l.2.2) :=
  ((continuous_of_discreteTopology (f:=a.keepMask)).comp
    (show Continuous (fun l : ℝ × Species.Phase => l.2.2.1) by fun_prop)).mul
    ((((a.decay_cont p).comp (show Continuous (fun l : ℝ × Species.Phase => l.2.2) by fun_prop)).neg.mul
      (continuous_const.sub continuous_fst)).rexp)

theorem tilted_deriv (h : Profile X) (r s u : ℝ) (z : Species.Phase) :
    HasDerivAt (fun t => a.tilted r s X t z) (a.change r s X u z) u := by
  have g := ((((hasDerivAt_id' u).const_sub s).const_mul (-a.trialDecay r z.2)).exp).const_mul
    (a.keepMask z.2.1)
  have b := ((h.time z).differentiable (by simp) u).hasDerivAt
  convert g.mul b using 1
  · rfl
  unfold change tilt
  ring

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

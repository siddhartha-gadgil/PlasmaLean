/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveProjection
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSlope

/-! # Identifying the undamped tritium contribution -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

def retain := slow_mask.transform

theorem retain_ae (Z : PhaseHilbert) : ⇑(retain Z) =ᵐ[Species.ν] remove (⇑Z) := by
  filter_upwards [slow_mask.ae Z] with z k
  rw [retain,k,remove,slowMask]
  split <;> simp

theorem freeze_fast (a : Rates) (q L s : ℝ) (Z : PhaseHilbert) :
    a.restFast q L s Z = a.fast q L s (retain Z) := by
  refine congrArg (current q L) ?_
  apply Lp.ext
  filter_upwards [(a.rest_rate_mask L (le_max_left (0:ℝ) s)).ae Z,
    (a.rate_mask L (le_max_left (0:ℝ) s)).ae (retain Z),retain_ae Z] with z k v w
  erw [k,v,w,remove,Rates.restRateMask]
  split <;> simp

theorem freeze_slow (a : Rates) (q L : ℝ) (Z : PhaseHilbert) :
    a.restSlow q L Z = a.slow q L (retain Z) + current q L (Z-retain Z) := by
  change current q L _ = current q L _ + _
  rw [← map_add]
  apply congrArg (current q L)
  apply Lp.ext
  filter_upwards [a.rest_slow_mask.ae Z,a.slow_mask.ae (retain Z),
    Lp.coeFn_add (a.slow_mask.transform (retain Z)) (Z-retain Z),
    Lp.coeFn_sub Z (retain Z),retain_ae Z] with z k v l m w
  erw [k,l,Pi.add_apply,v,m,Pi.sub_apply,w,remove,Rates.restSlowMask]
  split <;> simp

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

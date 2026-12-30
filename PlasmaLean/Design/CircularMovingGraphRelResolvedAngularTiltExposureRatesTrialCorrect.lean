/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialClock

/-! # The current of a two-profile angular trial -/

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

/-- At any nonnegative exposure, the surviving dipoles of the prescribed
source reproduce the trial current. Radial leading profiles carry no
current on the members lost to infinite angular rates. -/
theorem Pair.correct (h : a.Pair X Y) (k : Profile (a.rhs X Y))
    (q L : ℝ) (u : 0 ≤ s) :
    correction (a.slow q L) (a.fast q L) (fun t => pack (a.rhs X Y t)) s =
      current q L (pack (X s)) := by
  obtain ⟨_,_,r,p,d⟩ := h.lead.support
  obtain ⟨_,_,v,w,e⟩ := k.support
  have m := lt_min p w
  rw [← h.endpoint m q L s,← a.integrate_change h.lead m u,
    ← (current q L).integral_comp_comm (a.change_integrable h.lead.toProfile m s)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t b
  exact (a.read_tilted k (fun l z n => (min_le_right ..).trans (e l z n).2.1)
    m q L b.2).trans (h.residual k (fun l z n =>
      (min_le_left ..).trans (d l z n).2.1) m q L s t).symm

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialIntegral

/-! # Radial members have zero dipole at the endpoint -/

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

theorem Pair.endpoint (h : a.Pair X Y) (p : 0 < r) (q L s : ℝ) :
    current q L (pack (a.tilted r s X s)) = current q L (pack (X s)) := by
  have u := Trial.profile_mem h.lead.toProfile s
  have v := a.weight_mem h.lead.toProfile p s s
  symm
  rw [← sub_eq_zero,← map_sub,pack_sub u v]
  apply cancel (w:=fun i _ => if i ∈ a.lost then (1:ℝ)/2 else 0) q L (u.sub v)
    h.lead.toProfile s (fun _ => continuous_const) (fun _ _ _ => rfl)
  intro x i z
  by_cases l : i ∈ a.lost
  · have A (j : Fin 3) : Bath.AngleTest.curve (fun y => X s (x,i,y)) j z =
        fun _ => X s (x,i,z) := by
      funext t
      exact h.radial i l s x _ _ ((Kernel.axisRotation j t).norm_map z)
    have D : Bath.AngleTest.lap (fun y => X s (x,i,y)) z = 0 := by
      simp [Bath.AngleTest.lap,A]
    simp [tilted,tilt,keepMask,l,D]
  simp [tilted,tilt,keepMask,l]

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

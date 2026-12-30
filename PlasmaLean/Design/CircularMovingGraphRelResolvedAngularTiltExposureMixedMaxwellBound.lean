/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMaxwellNear

/-! # Combining the moving dipole and fixed-profile errors through the free Maxwell group -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable {R y η : ℝ} {Q : ℝ → ℝ}

theorem split_error (A B C D E : MaxwellGroup.State) (t : ℝ)
    (a : ‖A-B-C‖ ≤ η) (b : ‖free t B - E‖ ≤ η) (c : ‖free t C - D‖ ≤ η) :
    ‖free t A - (D+E)‖ ≤ 3*η := by
  have e : free t A - (D+E) =
      free t (A-B-C) + (free t B - E) + (free t C - D) := by
    rw [map_sub,map_sub]
    abel
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) c).trans ?_)
  rw [(free _).norm_map]
  linarith only [a,b]

theorem combined_estimate {d : BalancedPulse b W S w Λ L F hi (clock α)}
    (u : 0 < y) (p : 0 < s)
    (w : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (s/y)),
      ‖y • (d.evolution.J t - current₀ d) - (y*t) • pulseSlope d₀.profile.data α t -
        slopeAt d₀ (y*t)‖ ≤ η)
    (j : ∀ t ∈ Ioc (0:ℝ) (s/y),
      ‖free (s/y-t) ((y*t) • pulseSlope d₀.profile.data α t) -
        (y*t) • pulseSlope d₀.profile.data α 0‖ ≤ η)
    (k : ∀ t ∈ Ioc (0:ℝ) (s/y),
      ‖free (s/y-t) (slopeAt d₀ (y*t)) - slopeAt d₀ (y*t)‖ ≤ η) :
    ‖normalizedChange d (s/y) -
      (response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s +
        pulseSlope d₀.profile.data α 0)‖ ≤ 2/s * (3*η) := by
  rw [← combined_integral d₀ α p]
  apply transfer_bound d p u (combined_cont d₀ α s)
  filter_upwards [w,ae_restrict_mem measurableSet_Ioc] with t h e
  exact split_error _ _ _ _ _ _ h (j t e) (k t e)

end Mixed

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

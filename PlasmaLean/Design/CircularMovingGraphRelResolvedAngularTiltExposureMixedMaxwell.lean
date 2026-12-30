/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMaxwellBound

/-! # Strong electric-field response to tritium exposure in a bounded dipole background -/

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

/-- The bounded dipole rates may depend on the fast exposure scale. No fixed limiting rates
are required. The approximation of the current is the sole dynamical input. -/
theorem maxwell (p : 0 < s)
    (h : ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α →
      ∀ d : BalancedPulse b W S w Λ L F hi (clock α), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (s/y)),
          ‖y • (d.evolution.J t - current₀ d) - (y*t) • pulseSlope d₀.profile.data α t -
            slopeAt d₀ (y*t)‖ ≤ η) :
    ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α →
      ∀ d : BalancedPulse b W S w Λ L F hi (clock α), Measurement d →
        ‖normalizedElectric d (s/y) -
          (response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s +
            pulseSlope d₀.profile.data α 0)‖ ≤ η := by
  intro η e
  have z : 0 < η*s/6 := by positivity
  have q : ContinuousOn (slopeAt d₀) (Icc 0 s) := (slope_cont d₀).mono Icc_subset_Ici_self
  filter_upwards [eventually_gt_atTop (0:ℝ),h _ z,bounded_near d₀ R Q p z,near_profile q z]
    with y u g j k α a d r
  have l := combined_estimate d₀ u p (g α a d r) (j α a) k
  have x := project.le_of_opNorm_le electric_projection
    (normalizedChange d (s/y) -
      (response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s +
        pulseSlope d₀.profile.data α 0))
  rw [map_sub,map_add,electric_response d₀ p,electric_slope,one_mul] at x
  exact x.trans (l.trans_eq (by field_simp; norm_num))

end Mixed

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

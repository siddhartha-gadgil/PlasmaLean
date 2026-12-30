/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesMaxwellNear

/-! # Strong electric response along a compactified path of rate ratios -/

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

namespace Rates

variable {a : Rates} {α : ℕ → Fin 6 → ℝ} {R η y : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem maxwell (h : a.Path R α) (p : 0 < s)
    (c : ContinuousOn (a.slopeAt d₀) (Ici 0))
    (e : ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (s/α n 1)),
          ‖α n 1 • (d.evolution.J t - current₀ d) -
            (α n 1*t) • pulseSlope d₀.profile.data (α n) t - a.slopeAt d₀ (α n 1*t)‖ ≤ η) :
    ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
        ‖normalizedElectric d (s/α n 1) -
          (response (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d₀) s +
            pulseSlope d₀.profile.data (α n) 0)‖ ≤ η := by
  intro η u
  have z : 0 < η*s/6 := by positivity
  have q : ContinuousOn (a.slopeAt d₀) (Icc 0 s) := c.mono Icc_subset_Ici_self
  filter_upwards [h.high.eventually (eventually_gt_atTop (0:ℝ)),e _ z,dipole_near d₀ h p z,
    h.high.eventually (near_profile q z)] with n j m w k d r
  let B := pulseSlope d₀.profile.data (α n) 0
  have g : ContinuousOn (fun t => a.slopeAt d₀ t + t • B) (Icc 0 s) :=
    q.add (continuous_id.smul continuous_const).continuousOn
  have l : ‖normalizedChange d (s/α n 1) -
      (response (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d₀) s + B)‖ ≤
      2/s * (3*(η*s/6)) := by
    have b := add_linear B p q
    change _ = response (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L)
      (source d₀) s + B at b
    rw [← b]
    apply transfer_bound d p j g
    filter_upwards [m d r,ae_restrict_mem measurableSet_Ioc] with t a v
    exact Mixed.split_error _ _ _ _ _ _ a (w t v) (k t v)
  have i := project.le_of_opNorm_le electric_projection
    (normalizedChange d (s/α n 1) -
      (response (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d₀) s +
        pulseSlope d₀.profile.data (α n) 0))
  rw [map_sub,map_add,a.electric_profile,Mixed.electric_slope,one_mul] at i
  exact i.trans (l.trans_eq (by field_simp; norm_num))

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

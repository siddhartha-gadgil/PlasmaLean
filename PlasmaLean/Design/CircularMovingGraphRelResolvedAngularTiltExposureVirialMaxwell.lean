/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMaxwellNear

/-! # Uniform transfer from exposure-time current asymptotics to normalized Maxwell change -/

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

/-- At fixed positive exposure, uniform current convergence suffices for strong convergence of
the normalized electromagnetic increment. The reference launch field cancels exactly. -/
theorem maxwell (G : ℝ → MaxwellGroup.State) (p : 0 < s) (c : ContinuousOn G (Icc 0 s))
    (h : ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (s/y)),
          ‖y • (d.evolution.J t - current₀ d) - G (y*t)‖ ≤ η) :
    ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), Measurement d →
        ‖normalizedChange d (s/y) - (2/s^2) • ∫ t in Ioc (0:ℝ) s, G t‖ ≤ η := by
  intro η e
  have g : 0 < η*s/4 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),near_profile c g,h _ g] with y u a j d r
  apply (transfer_bound (K:=η*s/4+η*s/4) d p u c ?_).trans_eq (by field_simp; ring)
  filter_upwards [j d r,ae_restrict_mem measurableSet_Ioc] with t m i
  apply (norm_sub_le_norm_sub_add_norm_sub _ (free (s/y-t) (G (y*t))) _).trans
  rw [← map_sub,(free _).norm_map]
  exact add_le_add m (a t i)

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

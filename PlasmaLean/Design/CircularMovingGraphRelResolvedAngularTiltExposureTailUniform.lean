/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailNormalize
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailFloor

/-! # No constant measured energy coefficient on a late grid of tritium exposures -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

def limitField :=
  response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀)

theorem response_gap {b₀ : ℝ} (p : 0 < b₀) :
    ∀ᶠ t : ℝ in atTop, ∃ η > (0:ℝ),
    ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (Q : MaxwellGroup.State →L[ℝ] K), ‖Q‖ ≤ 1 → b₀ ≤ ‖Q (signal d₀)‖ → ∀ r : ℝ,
      ∃ s, Five t s ∧ η ≤ |‖Q (limitField d₀ s)‖^2 - r| := by
  obtain ⟨B,h⟩ := damped d₀
  obtain ⟨W,D,_,e⟩ := h.expansion (slow (chargeUnit ε) L)
  obtain ⟨η,i,k⟩ := grid_error _ _ W _ (half_pos (gap_pos L)) e p
  filter_upwards [k,eventually_ge_atTop 1] with t u v
  have a := zero_lt_one.trans_le v
  refine ⟨η/((5*t)^4/4),by positivity,?_⟩
  intro K _ _ Q n g r
  obtain ⟨s,l,m⟩ := u Q n g r
  exact ⟨s,l,normalize_gap Q _ r l v m⟩

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

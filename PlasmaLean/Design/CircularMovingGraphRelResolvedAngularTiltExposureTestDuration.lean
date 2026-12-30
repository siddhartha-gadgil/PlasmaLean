/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestJoules

/-! # A common upper bound on the length of every accurate quartic fit -/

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

variable {Y : ℝ → ℝ} {y η ρ : ℝ}

theorem Misses.smaller (h : Misses Y t y η) (p : 0 < ρ) (q : ρ ≤ η) :
    Misses Y t y ρ := by
  intro H
  obtain ⟨s,m,k⟩ := h H
  refine ⟨s,m,?_⟩
  by_cases l : 0 ≤ H*(s/y)^4
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right q l) k
  exact lt_of_lt_of_le (mul_neg_of_pos_of_neg p (lt_of_not_ge l)) (abs_nonneg _)

theorem Obstruction.smaller {r : Measurement d} (h : Obstruction d r δ t y η)
    (p : 0 < ρ) (q : ρ ≤ η) : Obstruction d r δ t y ρ :=
  ⟨h.1.smaller p q,fun _ u v w _ a => (h.2 _ u v w _ a).smaller p q⟩

theorem Obstruction.duration {r : Measurement d} (h : Obstruction d r δ t y η)
    (u : 1 ≤ t) (p : 0 < y) {H : ℝ} :
    (Tritium.Fits (electricJoules d) H η T → T < 5*t/y) ∧
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ E : Space, ‖E‖ = 1 → Tritium.Fits (Sensor.measuredJoules d D E r) H η T → T < 5*t/y :=
  ⟨h.1.duration u p,fun _ j k l _ n => (h.2 _ j k l _ n).duration u p⟩

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

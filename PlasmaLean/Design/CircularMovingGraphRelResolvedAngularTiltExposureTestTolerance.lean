/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailIntensity

/-! # Simultaneous transfer to every squared directional or total reading on a grid -/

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

theorem Five.eventually {ι : Type*} {l : Filter ι} {P : ℝ → ι → Prop} (p : 0 < t)
    (h : ∀ s > (0:ℝ), ∀ᶠ y in l, P s y) :
    ∀ᶠ y in l, ∀ s, Five t s → P s y := by
  filter_upwards [h t p,h (2*t) (by positivity),h (3*t) (by positivity),
    h (4*t) (by positivity),h (5*t) (by positivity)] with _ a b c d e s k
  rcases k with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem square_tolerance (Z : MaxwellGroup.State) {η : ℝ} (e : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ Y : MaxwellGroup.State, ‖Y - Z‖ ≤ ρ →
      |‖Y‖^2 - ‖Z‖^2| ≤ η ∧
      ∀ D : Set Space, ∀ E : Space, ‖E‖ = 1 →
        |‖Sensor.probe D E Y‖^2-‖Sensor.probe D E Z‖^2| ≤ η := by
  let ρ := min 1 (η/(2*‖Z‖+1))
  have i : 0 < ρ := by unfold ρ; positivity
  have j : ρ*(2*‖Z‖+ρ) ≤ η := calc
    _ ≤ ρ*(2*‖Z‖+1) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left ..)) i.le
    _ ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ⟨ρ,i,fun _ h => ⟨(square_error h le_rfl).trans j,
    fun _ _ u => (project_error (Relaxation.probe_cap _ u) h le_rfl).trans j⟩⟩

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

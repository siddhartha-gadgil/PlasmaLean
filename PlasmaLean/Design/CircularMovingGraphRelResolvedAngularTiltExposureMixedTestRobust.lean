/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestShift

/-! # Robustness to measurement errors at bounded electric offset -/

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

namespace Mixed

def Detected (U : Set Space) (V : MaxwellGroup.State) : Prop :=
  ∃ m > (0:ℝ), m ≤ ‖V‖ ∧ ∀ D : Set Space, U ⊆ D → ∀ E : Space, ‖E‖ = 1 →
    m ≤ ‖Sensor.probe D E V‖

def Separates (U : Set Space) (F : ℝ → MaxwellGroup.State) : Prop :=
  ∀ R : ℝ, ∀ᶠ t in atTop, ∃ η ∈ Ioo (0:ℝ) 1,
    ∃ ρ : ℝ → ℝ, (∀ s, 0 < ρ s) ∧ ∀ J : MaxwellGroup.State, ‖J‖ ≤ R →
      ∀ G : ℝ → MaxwellGroup.State, (∀ s, Five t s → ‖G s-(F s+J)‖ ≤ ρ s) →
        Varies (fun s => ‖G s‖^2) t η ∧
        ∀ D : Set Space, U ⊆ D → ∀ E : Space, ‖E‖ = 1 →
          Varies (fun s => ‖Sensor.probe D E (G s)‖^2) t η

theorem stable_norm (Z : MaxwellGroup.State) (R : ℝ) {η : ℝ} (e : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ J : MaxwellGroup.State, ‖J‖ ≤ R →
    ∀ Y : MaxwellGroup.State, ‖Y - (Z+J)‖ ≤ ρ →
      |‖Y‖^2 - ‖Z+J‖^2| ≤ η ∧
      ∀ D : Set Space, ∀ E : Space, ‖E‖ = 1 →
        |‖Sensor.probe D E Y‖^2-‖Sensor.probe D E (Z+J)‖^2| ≤ η := by
  let C := ‖Z‖+|R|
  have c : 0 ≤ C := by unfold C; positivity
  let ρ := min 1 (η/(2*C+1))
  have i : 0 < ρ := by unfold ρ; positivity
  have j : ρ*(2*C+ρ) ≤ η := calc
    _ ≤ ρ*(2*C+1) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left ..)) i.le
    _ ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨ρ,i,?_⟩
  intro J p Y h
  have u := (norm_add_le Z J).trans (add_le_add le_rfl (p.trans (le_abs_self _)))
  exact ⟨(square_error h u).trans j,
    fun _ _ v => (project_error (Relaxation.probe_cap _ v) h u).trans j⟩

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

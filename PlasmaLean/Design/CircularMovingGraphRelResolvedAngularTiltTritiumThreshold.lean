/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumUniform

/-! # A common threshold for all tritium rates and measurements -/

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


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

variable {η : ℝ}

/-- Availability at our fixed launch parameters, without uniqueness. -/
def AllRates (_ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Nonempty (Measurement d)

def Crosses (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (E : Space) (α : Fin 6 → ℝ) (η t y : ℝ) : Prop :=
  ∀ {d : BalancedPulse b W S w Λ L F hi (fun i z => rates α y i/z^3)}
    (r : Measurement d),
    (1+η)*Sensor.price D E (affine d₀ (α 0) 0)*t^4 < Sensor.measuredJoules d D E r t

/-- One launch, one background, one spatial window and one polarization.
The strict inequality holds for all sufficiently early t whenever the
tritium rate exceeds K/t, independently of the selected measurement. -/
def Threshold (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (E : Space) (α : Fin 6 → ℝ) (η : ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ σ > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) σ,
    ∀ y : ℝ, 0 ≤ y → K ≤ y*t → Crosses d₀ D E α η t y

theorem Overshoots.threshold (j : Overshoots d D E R η) (l : AllRates d)
    (p : ∀ i, 0 ≤ α i) (m : α 2 = 0) (n : α 0 = R) :
    Threshold d D E α η := by
  obtain ⟨d₀,⟨r₀⟩⟩ := l α p
  apply uniform_fast
  intro ρ q y
  let θ := fun t => rates α (ρ t)
  have f : FastPath α θ := rates_path p m q y
  let X := fun t => Σ w : BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3), Measurement w
  have a (t : ℝ) : Nonempty (X t) := by
    obtain ⟨w,⟨r⟩⟩ := l (θ t) (f.nonneg t)
    exact ⟨⟨w,r⟩⟩
  let P (t : ℝ) (x : X t) := (1+η)*Sensor.price D E (affine d (α 0) 0)*t^4 <
    Sensor.measuredJoules x.1 D E x.2 t
  suffices h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : X t, P t x by
    filter_upwards [h] with t ht w r
    exact ht ⟨w,r⟩
  apply uniform_choice a
  intro g
  have k := j f n r₀ (device:=fun t => (g t).1) (fun t => (g t).2)
  rw [← n] at k
  exact k

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

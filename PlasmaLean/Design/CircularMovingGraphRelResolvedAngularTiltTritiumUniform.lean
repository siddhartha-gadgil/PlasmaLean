/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumDiagonal

/-! # Uniform bounds from pathwise obstruction -/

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

theorem uniform_fast (P : ℝ → ℝ → Prop)
    (h : ∀ ρ : ℝ → ℝ, (∀ t, 0 ≤ ρ t) →
      Tendsto (fun t => ρ t*t) (𝓝[>] 0) atTop →
      ∀ᶠ t in 𝓝[>] (0:ℝ), P t (ρ t)) :
    ∃ K > (0:ℝ), ∃ σ > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) σ,
      ∀ r : ℝ, 0 ≤ r → K ≤ r*t → P t r := by
  by_contra! no
  obtain ⟨u,m,l,j⟩ := diagonal_times (fun n t => ∃ r : ℝ, 0 ≤ r ∧ n+1 ≤ r*t ∧ ¬ P t r)
    (fun n σ p => no (n+1) (by positivity) σ p)
  choose r b c f using fun n => (j n).2
  obtain ⟨ρ,p,a,e⟩ := diagonal_rates m (fun n => (j n).1) b c
  obtain ⟨n,k⟩ := (l.eventually (h ρ p a)).exists
  exact f n ((congrArg (P (u n)) (e n)).mp k)

theorem uniform_choice {X : ℝ → Type*} (p : ∀ t, Nonempty (X t))
    (P : ∀ t, X t → Prop)
    (h : ∀ f : ∀ t, X t, ∀ᶠ t in 𝓝[>] (0:ℝ), P t (f t)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y : X t, P t y := by
  have j (t : ℝ) : ∃ x : X t, P t x → ∀ y : X t, P t y := by
    by_cases q : ∀ y : X t, P t y
    · exact ⟨(p t).some,fun _ => q⟩
    obtain ⟨x,g⟩ := not_forall.mp q
    exact ⟨x,fun h => False.elim (g h)⟩
  choose f w using j
  exact (h f).mono (fun t ht => w t ht)

def rates (α : Fin 6 → ℝ) (r : ℝ) (i : Fin 6) := if i = 1 then r else α i

theorem rates_pos {r : ℝ} (p : ∀ i, 0 ≤ α i) (h : 0 ≤ r) :
    ∀ i, 0 ≤ rates α r i := by
  intro i
  unfold rates
  split
  · exact h
  exact p i

theorem rates_path (p : ∀ i, 0 ≤ α i) (h : α 2 = 0)
    {ρ : ℝ → ℝ} (j : ∀ t, 0 ≤ ρ t)
    (f : Tendsto (fun t => ρ t*t) (𝓝[>] 0) atTop) :
    FastPath α (fun t => rates α (ρ t)) where
  pos := p
  zero := h
  nonneg t := rates_pos p (j t)
  same _ _ k := (ite_eq_right k).symm
  fast := by simpa only [rates,ite_true] using f

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

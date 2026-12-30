/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerCount

/-! # Exact readings on the finite set of real-time crossings -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {P : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

structure Law (r : Measurement d) (A : Set Space) (X : Gross.Angle → Space)
    (P : Fin 4 → Measure Kinetic.Book) : Prop where
  sampled : Tally.Law r A X P
  good : ∀ i, ∀ᵐ z ∂P i, Good A i z

/-- One exceptional set per species suffices simultaneously for both
orientations and all continuous labels. -/
theorem Law.every (h : Law r A X P) (i : Fin 4) :
    ∀ᵐ z ∂P i, Good A i z ∧ (hits A z).Finite ∧ ∀ σ : ℝ, |σ| = 1 →
      passages A σ z = ((times A σ z).card : ℝ≥0∞) ∧
      ∀ g : Kinetic.State → ℝ, Continuous g →
        Tendsto (fun n => Tally.grid A σ g n z) atTop (𝓝 (sum A σ g z)) ∧
        Tally.marked A σ g z = sum A σ g z := by
  filter_upwards [h.good i] with z a
  exact ⟨a,a.finite,fun _ s => ⟨a.passages_eq s,fun _ c =>
    ⟨a.grid_limit s (fun _ _ => c.continuousAt),a.marked s (fun _ _ => c.continuousAt)⟩⟩⟩

theorem Law.transfer (h : Law r A X P) (i : Fin 4) (s : |σ| = 1)
    {g : Kinetic.State → ℝ} (c : Continuous g) {k : ℝ} (w : Tally.Trace A σ (P i) g k) :
    Integrable (sum A σ g) (P i) ∧ (∫ z, sum A σ g z ∂P i) = k := by
  have e : Tally.marked A σ g =ᵐ[P i] sum A σ g :=
    (h.good i).mono fun _ a => a.marked s fun _ _ => c.continuousAt
  exact ⟨w.integrable.congr e,(integral_congr_ae e.symm).trans w.mean⟩

theorem Law.phase (h : Law r A X P) :
    ∃ j : Chart A X, ∀ (i : Fin 4) (σ : ℝ), |σ| = 1 →
      ∀ g : Kinetic.State → ℝ, Continuous g →
        Integrable (sum A σ g) (P i) ∧
        (∫ z, sum A σ g z ∂P i) = Tally.flux j x i σ g := by
  obtain ⟨j,t⟩ := h.sampled.phase
  exact ⟨j,fun i _ s g c => h.transfer i s c (t i _ s g c)⟩

theorem Law.radial (h : Law r A X P) (i : Fin 4) {s : ℝ} (a : |σ| = 1) (b : |s| = 1)
    {φ : Space → ℝ} (c : Continuous φ) (k : IsotropicFlux.SymmetricWeight φ) :
    (∫ z, sum A σ (fun u => |φ u.2.2|) z ∂P i) = r.transfer X i φ s I :=
  (h.transfer i a (c.abs.comp (continuous_snd.comp continuous_snd))
    (h.sampled.radial i σ s a b φ c k)).2

theorem Law.energy (h : Law r A X P) (a : |σ| = 1) :
    (∑ i : Fin 4, ∫⁻ z, ENNReal.ofReal (sum A σ (Tally.joules i) z) ∂P i) =
      ENNReal.ofReal (Gross.energy x X I / 2) := by
  rw [← h.sampled.energy σ a]
  apply Finset.sum_congr rfl
  intro i _
  apply lintegral_congr_ae
  filter_upwards [h.good i] with z u
  exact congrArg ENNReal.ofReal (u.marked a (g:=Tally.joules i) (fun _ _ =>
    ((SI.smooth i).continuous.comp (continuous_snd.comp continuous_snd)).continuousAt)).symm

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

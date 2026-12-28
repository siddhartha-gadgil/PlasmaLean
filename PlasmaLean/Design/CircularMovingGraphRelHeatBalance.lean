/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatSI

/-! # Closed pulse balance for the controller store and emitted radiation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

open RelBackground

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Excess heat density of the reservoir provisioned before the pulse. -/
def absorbed (D : Set Space) (P : Parameters) (Δ : ℝ) (q : ℝ → Space → ℝ) :=
  excess D (provision P Δ) (temperature D q (provision P Δ))

/-- Accumulated energy and heat capacity times temperature rise coincide. -/
theorem absorbed_eq {D : Set Space} {q : ℝ → Space → ℝ} (h : Source D (ceiling P) q)
    {Δ : ℝ} (pd : 0 < Δ) : absorbed D P Δ q = gain D q := by
  funext t z
  exact (install h pd).balance t z

/-- Storing both channels locally or storing the controller output and
counting the photons at emission gives the same energy account. -/
theorem inventory (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (pl : 0 < Λ)
    {Δ t : ℝ} (pd : 0 < Δ) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, absorbed (wallSourceRegion v Λ) P Δ (cooling a.p P r.cells) t z) =
    (∫ z, gain (wallSourceRegion v Λ) r.input.powers.rad t z) +
    (∫ z, absorbed (wallSourceRegion v Λ) P Δ (controller a.p P r.cells) t z) := by
  obtain ⟨m,n⟩ := channels r pl
  rw [absorbed_eq (source r pl) pd,absorbed_eq n pd,
    ← integral_add (m.spatial_balance ht).1 (n.spatial_balance ht).1]
  apply integral_congr_ae
  filter_upwards with z
  rw [cooling_split]
  exact m.gain_add n t z

/-- The kinetic, electromagnetic, emitted photon and stored controller
energies sum to the initial total at every time, in joules. The photon
term counts emission and makes no assumption of local photon absorption. -/
theorem controller_balance {α : Fin 6 → ℝ}
    (r : MeteredRun v H x y ε P P₀ R N Q L s (fun i z => α i/z^3) W C Λ tol)
    (pl : 0 < Λ) (ch : Continuous H) (pos : ∀ i, 0 ≤ α i) {Δ : ℝ} (pd : 0 < Δ) :
    ∃ k : MemLp (H ∘ Dilation.back Λ) 2 volume, ∀ A : MaxwellGroup.State,
      A = 0 ∨ A = coilState k → ∀ t ∈ Icc (0:ℝ) 10,
      jouleUnit * Every.stored (r.run.run 0).u₀ A r.run.J r.cells t +
        (∫ z, gain (wallSourceRegion v Λ) r.input.powers.rad t z) +
        (∫ z, absorbed (wallSourceRegion v Λ) P Δ (controller a.p P r.cells) t z) =
      jouleUnit * Every.stored (r.run.run 0).u₀ A r.run.J r.cells 0 := by
  obtain ⟨k,w⟩ := conserve (r.energy_balance ch pos) (source r pl)
  refine ⟨k,?_⟩
  intro A h t ht
  rw [add_assoc,← inventory r pl pd ht,absorbed_eq (source r pl) pd]
  exact w A h t ht

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

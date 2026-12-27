/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapGlobalRaw

/-! # The kinetic and Maxwell equations without the auxiliary cutoffs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample


open FieldData


/-- Weak right hand side with unrestricted reaction, angular differential
operator and the Lorentz force of the actual current. -/
def kineticRHS (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (G : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State) (φ : Weight) :=
  initialMoment φ G +
    ((∫ t in (0:ℝ)..A, unrestricted b P L g φ t) + angularLimit A L g φ rate) +
    streamField m q A L g φ (fun t => ⇑(forced U (fun s => -J s) t)) H

/-- The radii bound the solution. No smoothing operator or sensor
occurs in this equation. -/
structure WholePulse (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (S L R M : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State) : Prop where
  measurable : ∀ i, Measurable (Function.uncurry (g i))
  density : AEStronglyMeasurable (cellsOf L g) (volume.restrict (slab S))
  bounds : ∀ᵐ z ∂volume.restrict (slab S), let u := cellsOf L g z;
    Box M u ∧ Ceiling fuels P.A u ∧ ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u y = 0
  support : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x,
    x ∉ closedBall 0 R → cellsOf L g (WithLp.toLp 2 (t,x)) = 0
  timeInt : Integrable J
  current : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t
  continuous : Continuous (forced U (fun t => -J t))
  balance : ∀ A ∈ Ioo 0 S, ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    (∀ i y, φ i (A,y) = 0) →
      0 = kineticRHS b P m q rate A L g x₀ U H J φ
  trace : ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    phaseMoment L g φ A =
      kineticRHS b P m q rate A L g x₀ U H J φ

theorem GlobalDynamics.whole {S L R M F : ℝ} {d : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {m q : Fin 6 → ℝ} {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {H : Space → Space}
    {x₀ : Total} {U : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    (a : GlobalDynamics (Sensors.radial _ d F hi) b P m q rate S L R g x₀ U H J)
    (l : L ≤ F) : WholePulse b P m q rate S L R M g x₀ U H J := by
  refine ⟨a.dynamics.measurable,a.dynamics.density,?_,a.support,a.timeInt,
    a.current,a.continuous,?_,?_⟩
  · exact a.dynamics.stopped.mono (fun _ k => ⟨k.box,k.fuel,k.support⟩)
  · intro A ha φ t c z
    have h := a.balance A ha φ t c z
    rw [terminalField,a.dynamics.raw_test l (Ioo_subset_Icc_self ha)] at h
    exact h
  filter_upwards [a.trace,ae_restrict_mem measurableSet_Ioc] with A j ha φ t c
  have h := j φ t c
  rw [terminalField,a.dynamics.raw_test l (Ioc_subset_Icc_self ha)] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

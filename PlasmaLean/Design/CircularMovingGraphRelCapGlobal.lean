/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldGlobal
public import PlasmaLean.Design.CircularMovingGraphRelCapVacuum

/-! # A single whole-space solution from fixed-device approximations -/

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

/-- A compact plasma and one continuous energy-space field history.
The current is extended integrably beyond the window. -/
structure GlobalDynamics (s : Sensors) (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (S L R : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State) : Prop where
  dynamics : LocalDynamics s b P m q rate S L g x₀ U H
  support : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x,
    x ∉ closedBall 0 R → cellsOf L g (WithLp.toLp 2 (t,x)) = 0
  timeInt : Integrable J
  current : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t
  continuous : Continuous (forced U (fun t => -J t))
  balance : ∀ A ∈ Ioo 0 S, ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    (∀ i y, φ i (A,y) = 0) →
      0 = terminalField s b P m q rate A L g x₀ (fun t => ⇑(forced U (fun s => -J s) t)) H φ
  trace : ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    phaseMoment L g φ A =
      terminalField s b P m q rate A L g x₀ (fun t => ⇑(forced U (fun s => -J s) t)) H φ

theorem LocalDynamics.globalize {s : Sensors} {b : Calibrated} {P : Parameters}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {S L R : ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space}
    (d : LocalDynamics s b P m q rate S L g x₀ U H)
    (pm : ∀ i, 0 < m i) (ps : 0 < S)
    (off : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x,
      x ∉ closedBall 0 R → cellsOf L g (WithLp.toLp 2 (t,x)) = 0) :
    ∃ J, GlobalDynamics s b P m q rate S L R g x₀ U H J := by
  obtain ⟨J,j,e⟩ := d.global_current pm ps off
  exact ⟨J,d,off,j,e,forced_local_cont U j.neg.locallyIntegrable,
    fun _ a _ h => d.global_balance j.integrableOn e a h,d.global_trace j.integrableOn e⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

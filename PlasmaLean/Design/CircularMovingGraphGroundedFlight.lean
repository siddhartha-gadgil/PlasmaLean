/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphModalFlow
public import PlasmaLean.Design.CircularMovingGraphForceTraceAll

/-! # A grounded self-consistent step from the fields and the initial measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} [Countable ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [DiscreteTopology ι] [BorelSpace ι] {M Q : ι → ℝ}
  {B : Space → Space} {ψ : Space → V} {U : Set Space}
  {h R C D : ℝ} {μ : Measure (ι × PhasePoint)}

/-- Bounded smooth field data and an integrable launch law produce a common
voltage and volume-preserving trajectories. Upon absorption, the field charge
counts only survivors and the energy counts all exits at first contact. -/
theorem grounded_flight (op : IsOpen U) (w : GrazingWall U) (ph : 0 ≤ h)
    (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (bB : ∀ x, ‖B x‖ ≤ C) (e : ∀ x, ‖fderiv ℝ ψ x‖ ≤ D)
    (van : ∀ y ∈ frontier U, ψ y = 0) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (pm : ∀ i, 0 < M i) (ac : μ.map Prod.snd ≪ (volume : Measure Space).prod volume)
    (init : ∀ᵐ x ∂μ, x.2.1 ∈ U)
    (iq : Integrable (fun x => Q x.1) μ)
    (ik : Integrable (fun x => kinetic (M x.1) x.2.2) μ) :
    ∃ F : ∀ i, ModalFlow B ψ (M i) (Q i),
      (∀ i z t, MeasurePreserving ((F i).run z t)
        ((volume : Measure Space).prod volume) ((volume : Measure Space).prod volume)) ∧
      let p := fun (x : ι × PhasePoint) z t => ((F x.1).run z t x.2).1
      let a := ∫ x, Q x.1 • ψ x.2.1 ∂μ
      let b := fun z => ∫ x, Q x.1 • killedMoment U h ψ (p x) z ∂μ
      let K := fun z (x : ι × PhasePoint) => kinetic (M x.1)
        ((F x.1).run z (terminalTime U h (p x z)) x.2).2
      ∃ z : V, z = center a (b z) ∧ Integrable (K z) μ ∧
        (∫ x, K z x ∂μ) + fieldEnergy (b z) =
          (∫ x, kinetic (M x.1) x.2.2 ∂μ) + fieldEnergy a := by
  choose F _ using fun i => modal_flow c s bB e (pm i) (Q i)
  exact ⟨F,fun i z t => (F i).preserves c s z t,
    flight_step F op w ph (s.differentiable (by norm_num)) van bd ac init iq ik⟩
end PlasmaLean.Circular.Construction.Flow.Persist.Bath

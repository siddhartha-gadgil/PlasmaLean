/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMatched

/-! # Uniform local Maxwell pair from observed dynamics and the planar solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {t S T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {g G : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
open Wedge
/-- One common retarded budget works for every patch and every stopping prefix. -/
theorem shield_pair (w : Sample τ f S L C a s par F z g)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law S L s par d (cropped L g) G)
    {W : SpaceSlots}
    (dom : ∀ i, ∀ᵐ y ∂Discrepancy.phase S L,
      |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ W i y.1 y.2) (B : ℝ) :
    ∃ K ≥ 0, ∀ {t R T₀ C₀ : ℝ} {A : Set Space} {U : Spacetime → Transport.Values}
        {m : Fin 6 → Remove.Domain → ℝ} {u : Cone.Box}
        {n : ℕ} {E₀ B₀ E₁ B₁ : Space → Space},
      t ≤ S → t ∈ Ioo 0 T → t ≤ T₀ → L ≤ R → IsCompact A →
      Packet.Discrepancy T₀ L C₀ m → Integrable U (region t A) →
      (∀ᵐ x ∂region t A, ‖U x‖ ≤ B) →
      (∀ᵐ x ∂region t A, |c.axial x.snd| < T₀+2 → fieldGap c r U x ≤ lift c u x) →
      (∀ i, ∀ᵐ y ∂phaseMeasure t L A, |c.axial y.1.snd| < T₀+2 →
        W i y.1 y.2 ≤ pulled c m i y) →
      closedBall (0:Space) (n+t) ⊆ A →
      (∀ i z p, p ∉ closedBall (0:Space) R → Q i z p = 0) →
      (∀ᵐ x ∂region t A, T₀+1 < |c.axial x.snd| → |c.axial x.snd| < T₀+2 →
        fieldGap c r U x = 0) →
      (∀ᵐ x ∂volume.restrict A, |c.axial x| < T₀+2 → E₀ x = 0) →
      (∀ᵐ x ∂volume.restrict A, |c.axial x| < T₀+2 → B₀ x = c.O.symm (H (c.axial x))) →
      Maxwell.Solution t R A masses (charges e) (slots (cropped L g))
        (Transport.electric ∘ U) (Transport.magnetic ∘ U) E₀ B₀ E₁ B₁ →
      TensorLaw t R A masses angle (slots (cropped L g)) (slots G) (Lab.forcePart e L g U)
        (shield c T₀) (fun x => rotate c.O (lineLaunch l r₀ Z (c.axial x))) →
      (∀ᵐ x ∂volume.restrict (ball (0:Space) n), lift c u (WithLp.toLp 2 (t,x)) ≠ 0 →
        |c.axial x| ≤ T₀+1 ∧ lift c u (WithLp.toLp 2 (t,x)) ≤
          ‖E₁ x - c.vector (signalE r) (t,x)‖ + ‖B₁ x - c.vector (signalB r) (t,x)‖) →
      Maxwell.Pair t R masses (charges e) angle c m u K n := by
  obtain ⟨K,p,h⟩ := shield_data c r w src law dom B
  refine ⟨K,p,?_⟩
  intro t R T₀ C₀ A U m u n E₀ B₀ E₁ B₁ lt lT l₀ lr k j iu bound field diff
    cover support outside startE startB physical kinetic terminal
  obtain ⟨data,agree⟩ := h lt lT.2.le l₀ lr k j iu bound field diff
  obtain ⟨a,b⟩ := gap_agreement c r outside
  have ht : t ∈ Icc 0 T := ⟨lT.1.le,lT.2.le⟩
  have initE : ∀ᵐ x ∂volume.restrict A, |c.axial x| < T₀+2 → E₀ x = (0 : Space → Space) x :=
    startE
  have initB : ∀ᵐ x ∂volume.restrict A, |c.axial x| < T₀+2 →
      B₀ x = Maxwell.Plane.trace c H x := startB
  exact ⟨A,shield c T₀,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,cover,shield_smooth c T₀,
    physical,Maxwell.Plane.solution r c ht k lr,kinetic,planar_law c r k lT lr src support _,
    ⟨a,b,shield_start c initE,shield_start c initB,agree⟩,data,
    shield_final c (X:=E₁) (Y:=B₁) (X':=fun x => c.vector (signalE r) (t,x))
      (Y':=fun x => c.vector (signalB r) (t,x)) terminal⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays

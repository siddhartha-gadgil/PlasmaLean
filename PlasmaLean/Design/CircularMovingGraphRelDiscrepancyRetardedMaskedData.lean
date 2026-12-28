/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMask

/-! # The physical source and discrepancy budget on every local patch -/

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

/-- Uniform source and velocity prices on every restricted comparison patch.
The source representative and phase representative need agree with their
planar comparison only as controlled on the support of χ. -/
theorem masked_data (w : Sample τ f S L C a s par F z g)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law S L s par d (cropped L g) G)
    (B : ℝ) :
    ∃ K ≥ 0, ∀ {t R T₀ C₀ : ℝ} {A : Set Space} {χ : Space → ℝ}
        {X Y : Spacetime → Space} {m : Fin 6 → Remove.Domain → ℝ} {u : Cone.Box},
      t ≤ S → t ≤ T → t ≤ T₀ → L ≤ R → IsCompact A → Continuous χ → (∀ x, |χ x| ≤ 1) →
      Packet.Discrepancy T₀ L C₀ m → Integrable X (region t A) → Integrable Y (region t A) →
      (∀ᵐ x ∂region t A, ‖X x‖ + ‖Y x‖ ≤ B) →
      (∀ᵐ x ∂region t A, |χ x.snd| * (‖X x - raisedField c (signalE r) x‖ +
        ‖Y x - raisedField c (signalB r) x‖) ≤ lift c u x) →
      (∀ i, ∀ᵐ y ∂phaseMeasure t L A, χ y.1.snd ≠ 0 →
        |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ pulled c m i y) →
      Data t R A (restrictSlots χ (slots (cropped L g) - slots (c.phase r)))
        (restrictSlots χ (slots G - slots (c.source Q)))
        (restrictSlots χ (forceGap c r (cropped L g) X Y)) c m u K := by
  obtain ⟨J,p,h⟩ := reaction_price c r s src
  let K := max J (‖charges e‖ * max B r.C)
  refine ⟨K,p.trans (le_max_left ..),?_⟩
  intro t R T₀ C₀ A χ X Y m u lt lT l₀ lr k cc b j ix iy bound field diff
  refine ⟨fun i => mask_int i (phase_int c r k w i) cc b,
    fun i => mask_int i (source_int c r k src law i) cc b,
    fun i => mask_int i (force_int c r k w lT ix iy i) cc b,
    fun i => diff_mask c r j lr l₀ k b i (diff i),
    mask_reaction (h w law lT lt lr) (le_max_left ..),?_⟩
  intro i
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae bound,
    Measure.quasiMeasurePreserving_fst.ae field] with y p₁ p₂
  have a := (c.limit_box r i).2 y.1 y.2
  have j := (Real.norm_of_nonneg a.1).trans_le a.2
  exact (kick_mask (F:=slots (cropped L g)) (H:=slots (c.phase r)) (charges e)
    X Y (raisedField c (signalE r)) (raisedField c (signalB r)) χ i y j p₁ p₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..)
        (add_nonneg (abs_nonneg _) (u.nonneg ..)))
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays

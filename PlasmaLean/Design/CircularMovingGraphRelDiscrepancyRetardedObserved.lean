/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedAgreement

/-! # Restricted comparison data for the physical observed fields -/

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
theorem shield_data (w : Sample τ f S L C a s par F z g)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law S L s par d (cropped L g) G)
    {W : SpaceSlots}
    (dom : ∀ i, ∀ᵐ y ∂Discrepancy.phase S L,
      |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ W i y.1 y.2) (B : ℝ) :
    ∃ K ≥ 0, ∀ {t R T₀ C₀ : ℝ} {A : Set Space} {U : Spacetime → Transport.Values}
        {m : Fin 6 → Remove.Domain → ℝ} {u : Cone.Box},
      t ≤ S → t ≤ T → t ≤ T₀ → L ≤ R → IsCompact A →
      Packet.Discrepancy T₀ L C₀ m → Integrable U (region t A) →
      (∀ᵐ x ∂region t A, ‖U x‖ ≤ B) →
      (∀ᵐ x ∂region t A, |c.axial x.snd| < T₀+2 → fieldGap c r U x ≤ lift c u x) →
      (∀ i, ∀ᵐ y ∂phaseMeasure t L A, |c.axial y.1.snd| < T₀+2 →
        W i y.1 y.2 ≤ pulled c m i y) →
      Data t R A (restrictSlots (shield c T₀) (slots (cropped L g) - slots (c.phase r)))
        (restrictSlots (shield c T₀) (slots G - slots (c.source Q)))
        (restrictSlots (shield c T₀) (forceGap c r (cropped L g)
          (Transport.electric ∘ U) (Transport.magnetic ∘ U))) c m u K ∧
      ∀ i, ∀ᵐ y ∂phaseMeasure t R A, (slots (cropped L g) - slots (c.phase r)) i y ≠ 0 →
        fderiv ℝ (shield c T₀) y.1.snd = 0 := by
  obtain ⟨K,p,h⟩ := masked_data c r w src law ((‖Transport.electric‖+‖Transport.magnetic‖)*B)
  refine ⟨K,p,?_⟩
  intro t R T₀ C₀ A U m u lt lT l₀ lr k j iu bound field diff
  have sub : phaseMeasure t L A ≤ Discrepancy.phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet t A ⊆ Pulse.slab S from
      fun _ x => ⟨x.1.1,x.1.2.trans_le lt⟩) le_rfl) le_rfl
  have dom' (i) : ∀ᵐ y ∂phaseMeasure t L A, shield c T₀ y.1.snd ≠ 0 →
      |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ pulled c m i y := by
    filter_upwards [ae_mono sub (dom i), diff i] with y hy dy b
    exact hy.trans (dy (shield_support c T₀ b))
  refine ⟨h lt lT l₀ lr k (shield_smooth c T₀).continuous (shield_bound c T₀) j
    (Transport.electric.integrable_comp iu) (Transport.magnetic.integrable_comp iu) ?_ ?_ dom',
    phase_agreement c r j l₀ lr k dom'⟩
  · filter_upwards [bound] with x hx
    refine le_trans (add_le_add (Transport.electric.le_opNorm (U x))
      (Transport.magnetic.le_opNorm (U x))) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  filter_upwards [field] with x hx
  change |shield c T₀ x.snd| * fieldGap c r U x ≤ lift c u x
  by_cases a : shield c T₀ x.snd = 0
  · rw [a,abs_zero,zero_mul]
    exact u.nonneg ..
  exact (mul_le_of_le_one_left (gap_nonneg c r U x) (shield_bound c T₀ x.snd)).trans
    (hx (shield_support c T₀ a))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays

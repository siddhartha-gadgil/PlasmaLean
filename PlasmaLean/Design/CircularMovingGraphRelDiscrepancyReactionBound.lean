/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionIntegral

/-! # Integrated reaction estimate with distinct input and output windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal
open Column.Sheet Column

variable {A L ε : ℝ} {D : Set Space} {V : Fin 6 → ℝ → ℝ}
    {ψ : Spacetime → ℝ} {φ : Fin 6 → XP → ℝ}

variable {T e M P B Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P B Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {s : Sensors}
    {F G : Fin 6 → Spacetime → Space → ℝ}


theorem reaction_bound (s : Sensors) (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K ≥ 0, ∀ {A ε : ℝ} {D J : Set Space} {F G : Fin 6 → Spacetime → Space → ℝ}
        {ψ : Spacetime → ℝ} {V : Fin 6 → ℝ → ℝ} {φ : Fin 6 → XP → ℝ},
      A ≤ T → Law A L s par d F G → (∀ i, Measurable (Function.uncurry (F i))) →
      (∀ i z p, p ∉ closedBall (0:Space) L → F i z p = 0) →
      (∀ᵐ z ∂volume.restrict (Pulse.slab A), ∀ i, F i z =ᵐ[volume]
        Comparison.slot (cellsOf L F z) i) →
      Integrable ψ (volume.restrict (sectionSet A D)) →
      (∀ᵐ x ∂volume.restrict (sectionSet A D), 0 ≤ ψ x) → IsCompact J →
      (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
      (∀ i, Measurable (φ i)) →
      (∀ i, ∀ᵐ z ∂sectionMeasure A D J, φ i z ∈ Icc 0 (probe ψ V i z)) →
      (∑ i, ∫ z, φ i z * difference G (c.source Q) i z ∂sectionMeasure A D J) ≤
        K * ∑ i, ∫ z, probe ψ V i z * difference F (c.phase r) i z
          ∂sectionMeasure A D (closedBall 0 L) := by
  obtain ⟨K,p,h⟩ := reaction_pointwise c r s src
  refine ⟨K,p,?_⟩
  intro A ε D J F G ψ V φ a law mf off b j n k w e le m l
  have i₁ := reaction_int c r src law j k w e m l
  have i₂ := phase_int c r law mf b j w e
  rw [reaction_fubini i₁,reaction_fubini i₂,← integral_const_mul]
  apply integral_mono_ae
    (integrable_finsetSum _ fun i _ => (i₁ i).integral_prod_left)
    ((integrable_finsetSum _ fun i _ => (i₂ i).integral_prod_left).const_mul K)
  filter_upwards [cylinder_ae h a,cylinder_ae law.packed le_rfl,cylinder_ae law.eq le_rfl,
    cylinder_ae b le_rfl,n,ae_all_iff.mpr (fun i => Measure.ae_ae_of_ae_prod (l i))]
    with x r₁ r₂ r₃ r₄ r₅ r₆
  exact r₁ (f:=fun i => F i x) (g:=fun i => G i x) (φ:=φ) w e le r₅ r₂ r₄ r₃
    (fun i => off i x) r₆

theorem representative_slot (h : ∀ᵐ z ∂volume.restrict (Pulse.slab A),
      OnBall par s L (fun i => F i z))
    (off : ∀ i z p, p ∉ closedBall (0:Space) L → F i z p = 0) :
    ∀ᵐ z ∂volume.restrict (Pulse.slab A), ∀ i, F i z =ᵐ[volume]
      Comparison.slot (cellsOf L F z) i := by
  filter_upwards [h] with z b
  intro i
  filter_upwards [species_ae b.cell i] with p e
  unfold Comparison.slot cellsOf
  rw [e,crop]
  by_cases a : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,a⟩)]
    rfl
  rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun m => a m.2),off i z p a]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy

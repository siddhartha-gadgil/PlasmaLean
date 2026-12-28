/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionPoint

/-! # Integrability of source and phase discrepancies on bounded patches -/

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


theorem controlled_product {J : Set Space} {U : XP → ℝ} {i : Fin 6} {N : ℝ}
    (j : Integrable ψ (volume.restrict (sectionSet A D))) (k : IsCompact J)
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (a : AEStronglyMeasurable U (sectionMeasure A D J))
    (b : ∀ᵐ z ∂sectionMeasure A D J, ‖U z‖ ≤ N)
    (m : Measurable (φ i)) (l : ∀ᵐ z ∂sectionMeasure A D J, φ i z ∈ Icc 0 (probe ψ V i z)) :
    Integrable (fun z => φ i z * U z) (sectionMeasure A D J) := by
  have h : Integrable (φ i) (sectionMeasure A D J) := by
    apply (probe_int j w p i k).mono' m.aestronglyMeasurable
    filter_upwards [l] with z hz
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  exact h.mul_bdd a b

theorem reaction_int {J : Set Space} (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law A L s par d F G)
    (j : Integrable ψ (volume.restrict (sectionSet A D))) (k : IsCompact J)
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (m : ∀ i, Measurable (φ i))
    (l : ∀ i, ∀ᵐ z ∂sectionMeasure A D J, φ i z ∈ Icc 0 (probe ψ V i z)) (i : Fin 6) :
    Integrable (fun z => φ i z * difference G (c.source Q) i z) (sectionMeasure A D J) := by
  obtain ⟨N,_,u⟩ := law.bound
  obtain ⟨Y,_,v⟩ := c.source_cap r src
  apply controlled_product j k w p _ (N:=N+Y) _ (m i) (l i)
  · exact ((law.meas i).sub (c.source_meas r src i)).norm.aestronglyMeasurable
  filter_upwards with z
  rw [difference,Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (u i _ _) (v i _ _))

theorem cylinder_ae {q : Spacetime → Prop} (h : ∀ᵐ z ∂volume.restrict (Pulse.slab T), q z)
    (l : A ≤ T) : ∀ᵐ z ∂volume.restrict (sectionSet A D), q z :=
  ae_mono (Measure.restrict_mono (show sectionSet A D ⊆ Pulse.slab T from fun _ a => ⟨a.1.1,a.1.2.trans_le l⟩) le_rfl) h

theorem phase_int (law : Law A L s par d F G)
    (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (b : ∀ᵐ z ∂volume.restrict (Pulse.slab A), ∀ i, F i z =ᵐ[volume]
      Comparison.slot (cellsOf L F z) i)
    (j : Integrable ψ (volume.restrict (sectionSet A D)))
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (i : Fin 6) :
    Integrable (fun z => probe ψ V i z * difference F (c.phase r) i z)
      (sectionMeasure A D (closedBall 0 L)) := by
  apply (probe_int j w p i (isCompact_closedBall _ _)).mul_bdd
    (c:=s.v.M+r.C) (((mf i).sub (c.limit_box r i).1).norm.aestronglyMeasurable)
  have a : ∀ᵐ x ∂volume.restrict (sectionSet A D), ∀ᵐ v ∂volume.restrict (closedBall (0:Space) L),
      F i x v ∈ Icc 0 s.v.M := by
    filter_upwards [cylinder_ae b le_rfl,cylinder_ae law.stop le_rfl] with x h q
    apply ae_restrict_of_ae
    filter_upwards [h i,species_ae q.box i] with v e g
    rwa [e]
  have j' : ∀ᵐ z ∂sectionMeasure A D (closedBall 0 L), F i z.1 z.2 ∈ Icc 0 s.v.M :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage (mf i))).mpr a
  filter_upwards [j'] with z e
  have f := (c.limit_box r i).2 z.1 z.2
  change ‖difference F (c.phase r) i z‖ ≤ s.v.M + r.C
  rw [difference,Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg e.1,Real.norm_of_nonneg f.1]
  exact add_le_add e.2 f.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPatch
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySourcePulse
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCellsCompare

/-! # Integrable weighted tests and localization of weak discrepancy limits -/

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

def probe (ψ : Spacetime → ℝ) (V : Fin 6 → ℝ → ℝ) (i : Fin 6) (y : XP) :=
  ψ y.1 * V i ‖y.2‖

theorem probe_int (h : Integrable ψ (volume.restrict (sectionSet A D)))
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (i : Fin 6) {K : Set Space} (k : IsCompact K) :
    Integrable (probe ψ V i) (sectionMeasure A D K) := by
  let σ := volume.restrict K
  have : IsFiniteMeasure σ := ⟨by simpa [σ] using k.measure_lt_top (μ:=volume)⟩
  apply (h.comp_fst σ).mul_bdd
    (((w i).cont p).measurable.comp measurable_snd.norm).aestronglyMeasurable (c:=1+(ε^2)⁻¹)
  filter_upwards with z
  rw [Function.comp_apply,Real.norm_of_nonneg ((w i).nonneg _)]
  rcases w i with a|a
  · rw [a]
    exact (inv_anti₀ (by positivity : 0 < ε^2) (le_add_of_nonneg_right (sq_nonneg ‖z.2‖))).trans
      (le_add_of_nonneg_left one_pos.le)
  rw [a]
  exact le_add_of_nonneg_right (by positivity)

theorem reaction_fubini {K : Set Space} {U : Fin 6 → XP → ℝ}
    (h : ∀ i, Integrable (U i) (sectionMeasure A D K)) :
    (∑ i, ∫ z, U i z ∂sectionMeasure A D K) =
      ∫ x in sectionSet A D, ∑ i, ∫ p in K, U i (x,p) := by
  simp_rw [fun i => integral_prod _ (h i)]
  exact (integral_finsetSum _ fun i _ => (h i).integral_prod_left).symm

theorem reaction_limit {F : Fin 6 → ℕ → XP → ℝ} {m : Fin 6 → XP → ℝ}
    (h : ∀ i, Weak (phase A L) (F i) (m i)) (k : IsCompact D)
    (j : Integrable ψ (volume.restrict (sectionSet A D)))
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ z, probe ψ V i z * F i n z ∂sectionMeasure A D (closedBall 0 L))
      atTop (𝓝 (∑ i, ∫ z, probe ψ V i z * m i z ∂sectionMeasure A D (closedBall 0 L))) := by
  have ms := (section_meas A k.measurableSet).prod (measurableSet_closedBall (x:=(0:Space)) (ε:=L))
  have e : (phase A L).restrict (sectionSet A D ×ˢ closedBall (0:Space) L) =
      sectionMeasure A D (closedBall 0 L) := by
    have sub : (sectionSet A D ×ˢ closedBall (0:Space) L) ⊆ Pulse.slab A ×ˢ closedBall (0:Space) L :=
      fun _ a => ⟨a.1.1,a.2⟩
    rw [phase,Average.ν,sectionMeasure,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict ms,inter_eq_left.mpr sub]
  apply tendsto_finsetSum
  intro i _
  have t := (h i).localize ms
  rw [e] at t
  exact t _ (probe_int j w p i (isCompact_closedBall _ _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy

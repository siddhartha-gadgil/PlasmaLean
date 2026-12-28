/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTest

/-! # Testing a single slot in the physical phase measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- A representative on the open observation cap, with genuine vanishing outside. -/
def Matches (R : ℝ) (i : Fin 6) (u : Species.Momentum → ℝ) (f : Space → ℝ) :=
  ∀ᵐ p ∂volume, u (i,p) = (ball 0 R).indicator f p

variable {R t : ℝ} {i : Fin 6} {a h f : Space → ℝ} {u : Species.Momentum → ℝ}

theorem select_integral (F : Species.Momentum → ℝ) {b : Space → ℝ}
    (ib : Integrable b (cap R)) (e : ∀ᵐ p ∂volume, F (i,p) = (ball 0 R).indicator b p)
    (other : ∀ j, j ≠ i → ∀ p, F (j,p) = 0) :
    (∫ y, F y ∂Species.μ) = ∫ p, b p ∂cap R := by
  have ec : Integrable (fun p => F (i,p)) :=
    ((integrable_indicator_iff measurableSet_ball).mpr ib).congr (e.mono fun _ h => h.symm)
  have j (k : Fin 6) : Integrable (fun p => F (k,p)) := by
    by_cases eq : k = i
    · exact eq.symm ▸ ec
    simp [other k eq]
  have m : AEStronglyMeasurable F Species.μ := by
    let G := fun y : Species.Momentum => (j y.1).aestronglyMeasurable.mk _ y.2
    have mg : Measurable G := measurable_from_prod_countable_right fun k =>
      (j k).aestronglyMeasurable.measurable_mk
    exact mg.aestronglyMeasurable.congr (all_species_ae fun k =>
      (j k).aestronglyMeasurable.ae_eq_mk.symm)
  have int : Integrable F Species.μ := (integrable_prod_iff m).mpr
    ⟨ae_of_all _ j,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  rw [integral_prod _ int,integral_count,Finset.sum_eq_single i]
  · rw [integral_congr_ae e,integral_indicator measurableSet_ball]
    rfl
  · intro k _ n
    simp [other k n]
  simp

theorem matches_integral (e : Matches R i u f) (F : Species.Momentum → ℝ)
    {b : Space → ℝ} (ib : Integrable b (cap R))
    (eq : ∀ p ∈ ball (0:Space) R, f p * F (i,p) = b p)
    (other : ∀ j, j ≠ i → ∀ p, F (j,p) = 0) :
    (∫ y, u y * F y ∂Species.μ) = ∫ p, b p ∂cap R := by
  apply select_integral (i := i) _ ib
  · filter_upwards [e] with p hp
    rw [hp]
    by_cases k : p ∈ ball (0:Space) R
    · simp only [indicator_of_mem k,eq p k]
    simp [k]
  intro j n p
  simp [other j n]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial

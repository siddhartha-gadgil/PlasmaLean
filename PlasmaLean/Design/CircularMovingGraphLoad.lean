/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMultiplier

/-! # Loads from locally finite energy fields on deformed domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

variable {U L : Set Space} {B : Space → Space} (cp : IsCompact L)
    (m : MemLp B 2 (volume.restrict (U ∩ L)))

/-- Restriction of the reference field to the region of metric variation. -/
theorem graphLoad_mem (cp : IsCompact L) (m : MemLp B 2 (volume.restrict (U ∩ L))) :
    MemLp (L.indicator B) 2 (volume.restrict U) := by
  rw [memLp_indicator_iff_restrict cp.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict cp.measurableSet,inter_comm]
  exact m

/-- The metric perturbation acts on the localized field, then projects onto gradients.
The reference field need not have finite energy at infinity. -/
def graphLoad : ShapeCoefficient →L[ℝ] gradientSpace U :=
  (gradientSpace U).orthogonalProjectionOnto.comp
    ((multiplier U).flip ((graphLoad_mem cp m).toLp _))

/-- The multiplier of the localized field is a representative of the actual forcing term. -/
theorem graphLoad_ae (A : ShapeCoefficient) (fix : ∀ y, y ∉ L → A y = 0) :
    ⇑(multiplier U A ((graphLoad_mem cp m).toLp (L.indicator B))) =ᵐ[volume.restrict U]
      fun y => A y (B y) := by
  let b := (graphLoad_mem cp m).toLp (L.indicator B)
  have ae : ⇑b =ᵐ[volume.restrict U] L.indicator B := (graphLoad_mem cp m).coeFn_toLp
  filter_upwards [multiplier_apply A b,ae] with y hy he
  rw [hy,he]
  by_cases h : y ∈ L
  · rw [indicator_of_mem h]
  rw [fix y h]
  rfl

include cp m in
/-- The load pairing is integrable against any finite energy gradient. -/
theorem graphLoad_integrable (A : ShapeCoefficient) (fix : ∀ y, y ∉ L → A y = 0)
    (v : gradientSpace U) : IntegrableOn (fun y => ⟪A y (B y),v.val y⟫) U := by
  let b := (graphLoad_mem cp m).toLp (L.indicator B)
  apply (L2.integrable_inner (𝕜 := ℝ) (multiplier U A b) v.val).congr
  filter_upwards [graphLoad_ae cp m A fix] with y hy
  rw [hy]

/-- The localization disappears from the weak equation when the coefficient vanishes
outside the chosen compact set. -/
theorem graphLoad_pair (A : ShapeCoefficient) (fix : ∀ y, y ∉ L → A y = 0)
    (v : gradientSpace U) :
    ⟪graphLoad cp m A,v⟫ = ∫ y in U, ⟪A y (B y),v.val y⟫ := by
  let b := (graphLoad_mem cp m).toLp (L.indicator B)
  change ⟪(gradientSpace U).orthogonalProjectionOnto (multiplier U A b),v⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [graphLoad_ae cp m A fix] with y hy
  rw [hy]

/-- A quantitative load estimate in terms of the localized field energy. -/
theorem graphLoad_bound (A : ShapeCoefficient) :
    ‖graphLoad cp m A‖ ≤ ‖A‖ * ‖(graphLoad_mem cp m).toLp (L.indicator B)‖ := by
  let b := (graphLoad_mem cp m).toLp (L.indicator B)
  exact ((gradientSpace U).norm_starProjection_apply_le (multiplier U A b)).trans
    (multiplier_apply_bound A b)

end PlasmaLean.Circular.Construction.Flow.Persist

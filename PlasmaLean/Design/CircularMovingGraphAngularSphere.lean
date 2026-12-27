/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAngularDrop
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Angular dissipation for actual densities on the Euclidean sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Filter Topology
open scoped RealInnerProductSpace

open Metric Set
open scoped Pointwise

/-- Unit velocity directions. -/
abbrev Direction := sphere (0 : Space) 1

/-- Surface measure in the Euclidean polar decomposition. -/
abbrev solidAngle := (volume : Measure Space).toSphere


/-- Restrict an orthogonal map to unit directions. -/
def onDirections (e : Space ≃ₗᵢ[ℝ] Space) : Direction ≃ₜ Direction :=
  e.toHomeomorph.subtype (fun x => by simp)

private theorem cone_preimage (e : Space ≃ₗᵢ[ℝ] Space) (s : Set Direction) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (onDirections e ⁻¹' s)) =
    e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨onDirections e y,hy,rfl⟩,(map_smul e r (y : Space)).symm⟩
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,h⟩
    refine ⟨r,hr,_,⟨(onDirections e).symm y,?_,rfl⟩,?_⟩
    · simpa using hy
    · apply e.injective
      rw [map_smul,← h]
      exact congrArg (r • ·) (congrArg Subtype.val ((onDirections e).apply_symm_apply y))

/-- Invariance follows by rotating the entire open cone in the unit ball. -/
theorem preserves_solidAngle (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (onDirections e) solidAngle solidAngle := by
  refine ⟨(onDirections e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (onDirections e).measurable hs]
  unfold solidAngle
  rw [Measure.toSphere_apply' _ ((onDirections e).measurable hs),
    Measure.toSphere_apply' _ hs,cone_preimage,
    e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

/-- Rotation of one angular density, by composition with the inverse. -/
def rotatedDensity (b : ℝ) (f : Direction → ℝ) (k : Turn) : Direction → ℝ :=
  f ∘ (onDirections ((turnLinear b k).toLinearIsometryEquiv rfl)).symm

private theorem unit_bound (x : Direction) : ‖(x : Space)‖ ≤ 1 := by
  exact le_of_eq (by simp)

/-- Each pushforward rotates the angular moment by the same matrix. -/
theorem rotated_moment (b : ℝ) {f : Direction → ℝ} (hf : Integrable f solidAngle)
    (k : Turn) :
    (∫ x, rotatedDensity b f k x • (x : Space) ∂solidAngle) =
    turn b k (∫ x, f x • (x : Space) ∂solidAngle) := by
  let e := (turnLinear b k).toLinearIsometryEquiv rfl
  have hi : Integrable (fun x => f x • (x : Space)) solidAngle :=
    hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (unit_bound x))
  rw [← (preserves_solidAngle e).integral_comp (onDirections e).measurableEmbedding
    (fun x => rotatedDensity b f k x • (x : Space))]
  change _ = e.toContinuousLinearEquiv.toContinuousLinearMap (∫ x, f x • (x : Space) ∂solidAngle)
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [map_smul]
  change f ((onDirections e).symm (onDirections e x)) • _ = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Six-rotation entropy drop for one actual shell density against the
surface measure. The denominator is the mass of this shell. -/
theorem sphere_drop (b : ℝ) {f : Direction → ℝ} (pf : ∀ x, 0 ≤ f x)
    (hf : Integrable f solidAngle) (hk : Integrable (fun x => entropy (f x) 1) solidAngle)
    (hp : 0 < ∫ x, f x ∂solidAngle) :
    (1-angularFactor b^2)*‖∫ x, f x • (x : Space) ∂solidAngle‖^2/
      (2 * ∫ x, f x ∂solidAngle) ≤
      (∫ x, entropy (f x) 1 ∂solidAngle) -
        ∫ x, entropy (angularMix (rotatedDensity b f) x) 1 ∂solidAngle := by
  let g := fun k => onDirections ((turnLinear b k).toLinearIsometryEquiv rfl)
  have mp (k) : MeasurePreserving (g k).symm solidAngle solidAngle :=
    MeasurePreserving.symm (g k).toMeasurableEquiv (preserves_solidAngle _)
  refine angular_drop (f := rotatedDensity b f) ?_ (fun k x => pf _) ?_
    continuous_subtypeVal.aestronglyMeasurable unit_bound ?_ hp (rotated_moment b hf) ?_
  · exact fun k => ((mp k).integrable_comp_emb (g k).symm.measurableEmbedding).mpr hf
  · exact fun k => ((mp k).integrable_comp_emb (g k).symm.measurableEmbedding).mpr hk
  · exact fun k => (mp k).integral_comp (g k).symm.measurableEmbedding f
  · exact fun k => (mp k).integral_comp (g k).symm.measurableEmbedding
      (fun x => entropy (f x) 1)

/-- The output entropy used in sphere_drop is integrable. -/
theorem sphere_entropy_integrable (b : ℝ) {f : Direction → ℝ} (pf : ∀ x, 0 ≤ f x)
    (hf : Integrable f solidAngle) (hk : Integrable (fun x => entropy (f x) 1) solidAngle) :
    Integrable (fun x => entropy (angularMix (rotatedDensity b f) x) 1) solidAngle := by
  let g := fun k => onDirections ((turnLinear b k).toLinearIsometryEquiv rfl)
  have mp (k) : MeasurePreserving (g k).symm solidAngle solidAngle :=
    MeasurePreserving.symm (g k).toMeasurableEquiv (preserves_solidAngle _)
  exact angularMix_integrable (f := rotatedDensity b f) (fun k x => pf _)
    (fun k => ((mp k).integrable_comp_emb (g k).symm.measurableEmbedding).mpr hf)
    (fun k => ((mp k).integrable_comp_emb (g k).symm.measurableEmbedding).mpr hk)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CurrentMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The polar decomposition of a current measure (paper, Proposition [currents])

A countably additive vector measure `J` with values in `EuclideanSpace ℝ ι` (`ι` finite) has
finite variation `|J|` (`isFiniteMeasure_variation`), and `J = j |J|` with `j` measurable and
`|j| = 1` everywhere (`exists_polar`). The density is assembled from the Radon–Nikodym
derivatives of the components of `J` with respect to `|J|` (`exists_density`); the identity
`|j μ| = |j| μ` (Mathlib's `Measure.variation_withDensityᵥ`) then forces `|j| = 1` almost
everywhere.

Hence the Biot–Savart theorem of `CurrentMeasure`, stated there for `J = j μ` with `μ` finite
and carried by a compact set and `j` bounded, applies to every compactly supported vector
measure (`biotSavart_vectorMeasure`).
-/

open Set MeasureTheory Filter
open scoped ENNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Polar

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- The `i`-th component of a vector measure with values in `EuclideanSpace ℝ ι`. -/
def component (J : VectorMeasure X (EuclideanSpace ℝ ι)) (i : ι) : SignedMeasure X :=
  J.mapRange (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap.toAddMonoidHom
    (EuclideanSpace.proj i).continuous

omit [Fintype ι] in
theorem component_apply (J : VectorMeasure X (EuclideanSpace ℝ ι)) (i : ι) (s : Set X) :
    component J i s = J s i := rfl

theorem eNorm_le_sum (v : EuclideanSpace ℝ ι) : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  classical
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [eNorm_smul, ← ofReal_norm (EuclideanSpace.single i (1 : ℝ)),
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, ENNReal.ofReal_one, mul_one]

theorem variation_le (J : VectorMeasure X (EuclideanSpace ℝ ι)) :
    J.variation ≤ ∑ i, (component J i).totalVariation :=
  VectorMeasure.variation_le_of_forall_eNorm_le fun E _ => by
    refine (eNorm_le_sum _).trans ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ => SignedMeasure.eNorm_le_totalVariation (component J i) E

/-- A vector measure in a finite-dimensional Euclidean space has finite variation. -/
instance isFiniteMeasure_variation (J : VectorMeasure X (EuclideanSpace ℝ ι)) :
    IsFiniteMeasure J.variation := by
  have : IsFiniteMeasure (∑ i, (component J i).totalVariation) :=
    ⟨by
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _⟩
  exact isFiniteMeasure_of_le _ (variation_le J)

/-- **Radon–Nikodym for vector measures**: `J = g |J|` with `g` integrable. -/
theorem exists_density (J : VectorMeasure X (EuclideanSpace ℝ ι)) :
    ∃ g : X → EuclideanSpace ℝ ι, Measurable g ∧ Integrable g J.variation ∧
      J.variation.withDensityᵥ g = J := by
  classical
  set μ := J.variation
  have hac : ∀ i, component J i ≪ᵥ μ.toENNRealVectorMeasure := fun i s hs => by
    have := VectorMeasure.absolutelyContinuous J hs
    rw [component_apply, this]
    rfl
  have hgi : ∀ i, Integrable ((component J i).rnDeriv μ) μ := fun i =>
    SignedMeasure.integrable_rnDeriv _ _
  set g : X → EuclideanSpace ℝ ι := fun x =>
    ∑ i, (component J i).rnDeriv μ x • EuclideanSpace.single i (1 : ℝ)
  have hint : Integrable g μ := integrable_finsetSum _ fun i _ => (hgi i).smul_const _
  refine ⟨g, Finset.measurable_sum _ fun i _ =>
    (SignedMeasure.measurable_rnDeriv _ _).smul_const _, hint, ?_⟩
  ext1 s hs
  rw [withDensityᵥ_apply hint hs,
    integral_finsetSum _ fun i _ => ((hgi i).smul_const _).integrableOn]
  simp_rw [integral_smul_const]
  have h1 : ∀ i, ∫ x in s, (component J i).rnDeriv μ x ∂μ = J s i := fun i => by
    rw [← withDensityᵥ_apply (hgi i) hs,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ (hac i), component_apply]
  simp_rw [h1]
  conv_rhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (J s)]
  simp

/-- **The polar decomposition**: `J = j |J|` with `j` measurable and `|j| = 1` everywhere. -/
theorem exists_polar [Nonempty ι] (J : VectorMeasure X (EuclideanSpace ℝ ι)) :
    ∃ j : X → EuclideanSpace ℝ ι, Measurable j ∧ (∀ x, ‖j x‖ = 1) ∧
      J.variation.withDensityᵥ j = J := by
  classical
  obtain ⟨g, hgm, hint, hJ⟩ := exists_density J
  set μ := J.variation
  have hv := Measure.variation_withDensityᵥ hint
  rw [hJ] at hv
  have hae : (fun _ => (1 : ℝ≥0∞)) =ᵐ[μ] fun x => ‖g x‖ₑ := by
    rw [← withDensity_eq_iff_of_sigmaFinite aemeasurable_const hgm.eNorm.aemeasurable,
      withDensity_const, one_smul]
    exact hv
  have hae' : ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
    filter_upwards [hae] with x hx
    have h1 : ENNReal.ofReal ‖g x‖ = 1 := by rw [ofReal_norm]; exact hx.symm
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_one] at this
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  set j : X → EuclideanSpace ℝ ι := fun x => if ‖g x‖ = 1 then g x else e
  have hj : Measurable j :=
    Measurable.ite (measurableSet_eq_fun hgm.norm measurable_const) hgm measurable_const
  have hjg : j =ᵐ[μ] g := by
    filter_upwards [hae'] with x hx
    simp [j, hx]
  refine ⟨j, hj, fun x => ?_, ?_⟩
  · by_cases hx : ‖g x‖ = 1
    · simp [j, hx]
    · simp [j, hx, he]
  · rw [← hJ]
    ext1 s hs
    rw [withDensityᵥ_apply (hint.congr hjg.symm) hs,
      withDensityᵥ_apply hint hs]
    exact integral_congr_ae (ae_restrict_of_ae hjg)

/-- A vector measure carried by `K` (it vanishes on measurable subsets of `Kᶜ`) has variation
carried by `K`. -/
theorem variation_compl_eq_zero {V : Type*} [NormedAddCommGroup V] (J : VectorMeasure X V)
    {K : Set X} (hK : MeasurableSet K) (hJK : ∀ s, s ⊆ Kᶜ → MeasurableSet s → J s = 0) :
    J.variation Kᶜ = 0 :=
  (VectorMeasure.variation_apply_eq_zero hK.compl).mpr hJK

end PlasmaLean.Fields.Polar

namespace PlasmaLean.Fields

open Polar

/-- **Proposition [currents] for vector measures.** A vector measure `J` on `ℝ³`, carried by a
compact set `K`, is `J = j |J|` with `|j| = 1`, and `|J|` is finite and carried by `K`. If
`div J = 0`, its Biot–Savart field is a vacuum field off `K` and decays as `O(|x|⁻³)`. -/
theorem biotSavart_vectorMeasure (J : VectorMeasure Space Space) {K : Set Space}
    (hK : IsCompact K) (hJK : ∀ s, s ⊆ Kᶜ → MeasurableSet s → J s = 0) :
    ∃ j : Space → Space, Measurable j ∧ (∀ y, ‖j y‖ = 1) ∧ J.variation.withDensityᵥ j = J ∧
      J.variation Kᶜ = 0 ∧
      (DivFreeCurrent J.variation j →
        Vacuum.VacuumField Kᶜ (biotSavartMeasure J.variation j) ∧
        ∃ R C : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ Kᶜ ∧
          ∀ x : Space, R < ‖x‖ → ‖biotSavartMeasure J.variation j x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) := by
  obtain ⟨j, hj, hj1, hJ⟩ := exists_polar J
  have hμK := variation_compl_eq_zero J hK.isClosed.measurableSet hJK
  have hjb : ∀ y, ‖j y‖ ≤ 1 := fun y => (hj1 y).le
  refine ⟨j, hj, hj1, hJ, hμK, fun hdiv => ⟨?_, ?_⟩⟩
  · exact vacuumField_biotSavartMeasure hdiv hK hμK hj.aestronglyMeasurable hjb
  · exact biotSavartMeasure_decay hdiv hK hμK hj.aestronglyMeasurable hjb

end PlasmaLean.Fields

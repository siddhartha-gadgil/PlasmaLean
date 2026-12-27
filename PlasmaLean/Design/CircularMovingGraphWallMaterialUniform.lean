/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallMaterialRates

/-! # Uniform differentiation of a physical field on a compact cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Space} {F : ℝ → Space → E}

/-- Joint C¹ regularity near the initial slice gives a C¹ path in the
uniform norm after a spatial cutoff supported in the regularity region. -/
theorem material_sup (cp : IsCompact K)
    (sm : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (0, x)) :
    ∃ b : ℝ → BoundedContinuousFunction Space E, ContDiffAt ℝ 1 b 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, b r x = F r x := by
  let S := {y | ContDiffAt ℝ 1 (Function.uncurry F) y}
  have a : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨r, x⟩ ⟨(rfl : r = 0), hx⟩
    exact mem_interior_iff_mem_nhds.mpr ((sm x hx).eventually (by simp))
  obtain ⟨I, U, oi, ou, hi, hu, good⟩ :=
    generalized_tube_lemma isCompact_singleton cp isOpen_interior a
  obtain ⟨δ, pd, hδ⟩ := cp.exists_cthickening_subset_open ou hu
  obtain ⟨χ, cχ, _, supp, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening cp.isClosed (self_subset_thickening pd K)
  let G := fun r x => χ x • F r x
  have fix : ∀ r x, x ∉ cthickening δ K → G r x = 0 := by
    intro r x hx
    have eq : χ x = 0 := by
      by_contra hn
      exact hx (thickening_subset_cthickening δ K (supp ▸ (show x ∈ Function.support χ from hn)))
    simp [G, eq]
  have reg : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x, ContDiffAt ℝ 1 (Function.uncurry G) (r, x) := by
    filter_upwards [oi.mem_nhds (hi (mem_singleton 0))] with r hr x
    by_cases h : x ∈ U
    · have cx : ContDiffAt ℝ 1 (Function.uncurry F) (r, x) :=
        interior_subset (good (show (r, x) ∈ I ×ˢ U from ⟨hr, h⟩))
      have c : ContDiff ℝ 1 χ := by simpa using cχ
      exact (c.comp contDiff_snd).contDiffAt.smul cx
    · have nh : (cthickening δ K)ᶜ ∈ 𝓝 x :=
        isClosed_cthickening.isOpen_compl.mem_nhds (fun h' => h (hδ h'))
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds nh] with y hy
      exact fix _ _ hy
  obtain ⟨b, cb, eb⟩ := sup_regular G cp.cthickening fix reg
  refine ⟨b, cb, ?_⟩
  filter_upwards [eb] with r hr x hx
  rw [hr, show G r x = χ x • F r x from rfl, (one x).mp hx, one_smul]

/-- A jointly regular family can be represented as a path of continuous
functions on the compact cell and differentiated in that Banach space. -/
theorem material_uniform [CompactSpace ↥K]
    (sm : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (0, x)) :
    ∃ a : ℝ → C(↥K, E), ContDiffAt ℝ 1 a 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : K, F r x = a r x := by
  obtain ⟨b, cb, eb⟩ := material_sup (isCompact_iff_compactSpace.mpr inferInstance) sm
  let J : BoundedContinuousFunction Space E →ₗ[ℝ] C(↥K, E) :=
    { toFun := fun f => ⟨fun x => f x, f.continuous.comp continuous_subtypeVal⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le (f) : ‖J f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact ((J f).norm_le (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm _
  let T := J.mkContinuous 1 le
  refine ⟨T ∘ b, T.contDiff.contDiffAt.comp _ cb, ?_⟩
  filter_upwards [eb] with r hr x using (hr x x.property).symm

/-- Identifying the derivative on a dense subset suffices. The derivative
extends to the boundary by continuity, giving the uniform rate there too. -/
theorem material_uniform_rate [CompactSpace ↥K] {D : Set Space} {U : Space → E}
    (sub : D ⊆ K) (dense : K ⊆ closure D)
    (sm : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (0, x))
    (cu : ContinuousOn U K)
    (rate : ∀ x ∈ D, HasDerivAt (fun s => F s x) (U x) 0) :
    ∃ a : ℝ → C(↥K, E), ContDiffAt ℝ 1 a 0 ∧
      HasDerivAt a ⟨K.domRestrict U, continuousOn_iff_continuous_domRestrict.mp cu⟩ 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : K, F r x = a r x := by
  obtain ⟨a, ca, ea⟩ := material_uniform sm
  refine ⟨a, ca, ?_, ea⟩
  have d := (ca.differentiableAt one_ne_zero).hasDerivAt
  have e : ⇑(deriv a 0) = K.domRestrict U := by
    refine ((denseRange_inclusion_iff sub).mpr dense).equalizer (deriv a 0).continuous
      (continuousOn_iff_continuous_domRestrict.mp cu) ?_
    funext x
    let y := inclusion sub x
    have dy := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt 0 d
    exact dy.unique ((rate x x.property).congr_of_eventuallyEq
      (ea.mono (fun r h => (h y).symm)))
  exact (show deriv a 0 = ⟨K.domRestrict U, continuousOn_iff_continuous_domRestrict.mp cu⟩
    from DFunLike.ext' e) ▸ d

end Compact

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

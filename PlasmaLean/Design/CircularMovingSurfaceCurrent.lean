/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumPressure
public import PlasmaLean.Theory.Fields.CurrentMeasure

/-! # Vacuum fields from closed surface currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open scoped RealInnerProductSpace ContDiff
open PhaseData

def surfaceCurrent (j : Plane → Space) (x : Space) :=
  (4*π)⁻¹ • ∫ q, cross (j q) (inverseCube (x - i.toTestFace.map q)) ∂cellMeasure

private theorem surface_density {j : Plane → Space} (cj : Continuous j)
    (desc : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → j p = j q) :
    ∃ (J : Space → Space) (M : ℝ), Measurable J ∧ (∀ x, ‖J x‖ ≤ M) ∧
      ∀ᵐ q ∂cellMeasure, J (i.toTestFace.map q) = j q := by
  classical
  let K := i.toTestFace.map
  have ck : Continuous K := i.ak.continuous
  have cc : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  let J (x : Space) := if h : x ∈ K '' angularCell then j h.choose else 0
  have off (x) (h : x ∉ K '' angularCell) : J x = 0 := by unfold J; rw [dite_eq_right h]
  have val (q) (hq : q ∈ angularCell) : J (K q) = j q := by
    have h : K q ∈ K '' angularCell := mem_image_of_mem _ hq
    unfold J
    rw [dite_eq_left h]
    exact desc _ _ h.choose_spec.2
  obtain ⟨M,b⟩ := cc.exists_bound_of_continuousOn cj.continuousOn
  refine ⟨J,max M 0,measurable_of_isClosed ?_,?_,?_⟩
  · intro t ht
    have e : J ⁻¹' t = K '' (angularCell ∩ j ⁻¹' t) ∪
        ((K '' angularCell)ᶜ ∩ (fun _ : Space => (0:Space)) ⁻¹' t) := by
      ext x
      by_cases h : x ∈ K '' angularCell
      · obtain ⟨p,hp,rfl⟩ := h
        constructor
        · intro m
          exact Or.inl ⟨p,⟨hp,by simpa [val p hp] using m⟩,rfl⟩
        · rintro (⟨q,⟨hq,hqt⟩,eq⟩|⟨hc,_⟩)
          · rw [mem_preimage,← eq,val q hq]
            exact hqt
          · exact False.elim (hc (mem_image_of_mem _ hp))
      · constructor
        · intro m
          exact Or.inr ⟨h,by simpa only [mem_preimage,off x h,norm_zero] using m⟩
        · rintro (⟨q,⟨hq,_⟩,eq⟩|⟨_,h0⟩)
          · exact False.elim (h ⟨q,hq,eq⟩)
          · simpa only [mem_preimage,off x h,norm_zero] using h0
    rw [e]
    exact (((cc.inter_right (ht.preimage cj)).image ck).isClosed.measurableSet).union
      ((cc.image ck).isClosed.measurableSet.compl.inter
        (ht.preimage continuous_const).measurableSet)
  · intro x
    by_cases h : x ∈ K '' angularCell
    · obtain ⟨p,hp,rfl⟩ := h
      rw [val p hp]
      exact (b p hp).trans (le_max_left _ _)
    · simpa only [mem_preimage,off x h,norm_zero] using le_max_right M (0:ℝ)
  · rw [cellMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
    exact val _ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hq)

private theorem surface_measure {j : Plane → Space} (cj : Continuous j)
    (desc : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → j p = j q)
    (hdiv : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ q, inner ℝ (gradient φ (i.toTestFace.map q)) (j q) ∂cellMeasure) = 0) :
    ∃ (J : Space → Space) (M : ℝ),
      let ν := cellMeasure.map i.toTestFace.map
      DivFreeCurrent ν J ∧ ν (range i.toTestFace.map)ᶜ = 0 ∧
      AEStronglyMeasurable J ν ∧ (∀ x, ‖J x‖ ≤ M) ∧ i.surfaceCurrent j = biotSavartMeasure ν J := by
  obtain ⟨J,M,m,b,v⟩ := i.surface_density cj desc
  let K := i.toTestFace.map
  let ν := cellMeasure.map K
  have mk : Measurable K := i.ak.continuous.measurable
  have s : ν (range K)ᶜ = 0 := by
    unfold ν
    have cl : IsClosed (range K) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    rw [Measure.map_apply mk cl.measurableSet.compl]
    simp
  refine ⟨J,M,?_,s,m.aestronglyMeasurable,b,?_⟩
  · intro φ cφ kφ
    have cg : Continuous (gradient φ) := by
      unfold _root_.gradient
      exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
        (cφ.continuous_fderiv (by simp))
    have ms : AEStronglyMeasurable (fun y => inner ℝ (gradient φ y) (J y)) ν :=
      cg.aestronglyMeasurable.inner m.aestronglyMeasurable
    rw [integral_map mk.aemeasurable ms,← hdiv φ cφ kφ]
    apply integral_congr_ae
    filter_upwards [v] with q hq
    rw [hq]
  · funext x
    have mi : Measurable (fun y : Space => inverseCube (x-y)) := by
      unfold inverseCube
      fun_prop
    have ms : AEStronglyMeasurable (fun y => cross (J y) (inverseCube (x-y))) ν :=
      crossBilinear.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (m.aestronglyMeasurable.prodMk mi.aestronglyMeasurable)
    unfold biotSavartMeasure surfaceCurrent
    rw [integral_map mk.aemeasurable ms]
    congr 1
    apply integral_congr_ae
    filter_upwards [v] with q hq
    rw [hq]

theorem surface_vacuum {j : Plane → Space} (cj : Continuous j)
    (desc : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → j p = j q)
    (hdiv : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ q, inner ℝ (gradient φ (i.toTestFace.map q)) (j q) ∂cellMeasure) = 0) :
    VacuumField (range i.toTestFace.map)ᶜ (i.surfaceCurrent j) := by
  obtain ⟨J,M,h,s,m,b,e⟩ := i.surface_measure cj desc hdiv
  rw [e]
  exact vacuumField_biotSavartMeasure h i.emb.periodicTorus.isCompact_range_torusMap s m b

theorem surface_decay {j : Plane → Space} (cj : Continuous j)
    (desc : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → j p = j q)
    (hdiv : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ q, inner ℝ (gradient φ (i.toTestFace.map q)) (j q) ∂cellMeasure) = 0) :
    ∃ R C : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ (range i.toTestFace.map)ᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖i.surfaceCurrent j x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  obtain ⟨J,M,h,s,m,b,e⟩ := i.surface_measure cj desc hdiv
  rw [e]
  exact biotSavartMeasure_decay h i.emb.periodicTorus.isCompact_range_torusMap s m b

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeGradient
public import PlasmaLean.Design.CircularMovingCompactTube

/-! # Change of variables on a two-sided tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

private def openBand (h : ℝ) := Ioo (-h) h ×ˢ angularOpen

private theorem band_ae (h : ℝ) : cellBand h =ᵐ[volume] openBand h := by
  have e (a b : ℝ) : Icc a b =ᵐ[volume] Ioo a b :=
    (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc).symm
  exact Measure.set_prod_ae_eq (e _ _) (Measure.set_prod_ae_eq (e _ _) (e _ _))

private theorem band_seam_null {P : BoxPoint → Space} {h : ℝ}
    (reg : ∀ x ∈ cellBand h, ContDiffAt ℝ 1 P x) :
    P '' cellBand h =ᵐ[volume] P '' openBand h := by
  obtain ⟨e,pres⟩ := box_equiv
  have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (volume : Measure BoxPoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have sub : openBand h ⊆ cellBand h :=
    prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have diff : DifferentiableOn ℝ (e.symm ∘ P) (cellBand h \ openBand h) :=
    fun x hx => (e.symm.differentiableAt.comp x
      ((reg x hx.1).differentiableAt one_ne_zero)).differentiableWithinAt
  have null := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff
    (ae_eq_set.mp (band_ae h)).1
  refine ae_eq_set.mpr ⟨?_,by rw [sdiff_eq_empty.mpr (image_mono sub),measure_empty]⟩
  rw [← pres.map_eq,emb.map_apply]
  apply measure_mono_null _ null
  rintro x ⟨⟨z,hz,hx⟩,ne⟩
  exact ⟨z,⟨hz,fun m => ne ⟨z,m,hx⟩⟩,by simp [hx]⟩

theorem CurvedFace.band_bulk (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < d →
      ∀ D ⊆ i.tube '' cellBand h, ∀ P : Space → ℝ, Continuous P → (∀ x, 0 ≤ P x) →
        (∫ x in D, P x) ≤ C * ∫ p in cellBand h, P (i.tube p) := by
  obtain ⟨d,pd,chart⟩ := i.tube_injective
  obtain ⟨M,bd⟩ := (compact_cellBand d).exists_bound_of_continuousOn i.jac_continuous.continuousOn
  let C := |M| + 1
  refine ⟨d,C,pd,by unfold C; positivity,?_⟩
  intro h _ hd D sub P c nonneg
  have an := i.tube_analytic i.normal_analytic
  have cp := compact_cellBand h
  have int := c.continuousOn.integrableOn_compact (μ := volume) (cp.image an.continuous)
  refine (setIntegral_mono_set int (Eventually.of_forall nonneg) (Eventually.of_forall sub)).trans ?_
  have ms : MeasurableSet (openBand h) := measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [setIntegral_congr_set (band_seam_null (P := i.tube) (h := h) (fun x _ => (an x trivial).contDiffAt)),
    cell_change cart_preserves ms (fun x _ => (an x trivial).differentiableAt) (chart.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hd.le) hd.le) (Subset.refl _))),
    ← setIntegral_congr_set (band_ae h),← integral_const_mul]
  have ct := c.comp an.continuous
  apply integral_mono_ae ((i.jac_continuous.mul ct).continuousOn.integrableOn_compact cp)
    ((continuous_const.mul ct).continuousOn.integrableOn_compact cp)
  filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
  have xm : x ∈ cellBand d := ⟨⟨(neg_le_neg hd.le).trans hx.1.1,hx.1.2.trans hd.le⟩,hx.2⟩
  have le : boxJac cartEquiv i.tube x ≤ C := (le_abs_self _).trans
    ((bd x xm).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  exact mul_le_mul_of_nonneg_right le (nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow

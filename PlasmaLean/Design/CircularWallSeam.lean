/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBoxEquiv
public import PlasmaLean.Design.CircularWallCellChange

/-! # The seam of a smooth spatial chart has zero volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

theorem seam_null {P : BoxPoint → Space} {h : ℝ}
    (reg : ∀ x ∈ cutBox h, ContDiffAt ℝ 1 P x) :
    P '' cutBox h =ᵐ[volume] P '' openCell h := by
  obtain ⟨e,pres⟩ := box_equiv
  have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (volume : Measure BoxPoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have sub : openCell h ⊆ cutBox h :=
    prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have diff : DifferentiableOn ℝ (e.symm ∘ P) (cutBox h \ openCell h) :=
    fun x hx => (e.symm.differentiableAt.comp x
      ((reg x hx.1).differentiableAt one_ne_zero)).differentiableWithinAt
  have null := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff
    (ae_eq_set.mp (cutBox_ae_openCell h)).1
  refine ae_eq_set.mpr ⟨?_,by rw [sdiff_eq_empty.mpr (image_mono sub),measure_empty]⟩
  rw [← pres.map_eq,emb.map_apply]
  apply measure_mono_null _ null
  rintro x ⟨⟨z,hz,hx⟩,ne⟩
  exact ⟨z,⟨hz,fun m => ne ⟨z,m,hx⟩⟩,by simp [hx]⟩

end Persist

end PlasmaLean.Circular.Construction.Flow

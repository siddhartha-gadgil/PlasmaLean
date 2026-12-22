/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCell

/-! # Volume integral over a parametrized vacuum cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def boxJac (e : BoxPoint ≃L[ℝ] Space) (P : BoxPoint → Space) (x : BoxPoint) :=
  |(e.symm.toContinuousLinearMap.comp (fderiv ℝ P x)).det|

theorem cell_change {e : BoxPoint ≃L[ℝ] Space} (pres : MeasurePreserving e volume volume)
    {P : BoxPoint → Space} {s : Set BoxPoint} (ms : MeasurableSet s)
    (reg : ∀ x ∈ s, DifferentiableAt ℝ P x) (inj : InjOn P s) (g : Space → ℝ) :
    (∫ y in P '' s, g y) = ∫ x in s, boxJac e P x * g (P x) := by
  have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have eq : P '' s = e '' ((e.symm ∘ P) '' s) := by
    simp [image_image]
  have : (volume : Measure BoxPoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have ch := integral_image_eq_integral_abs_det_fderiv_smul volume ms
    (f := e.symm ∘ P) (fun x hx =>
      (e.symm.hasFDerivAt.comp x (reg x hx).hasFDerivAt).hasFDerivWithinAt)
    (e.symm.injective.injOn.comp inj (mapsTo_image _ _)) (g ∘ e)
  rw [eq,pres.setIntegral_image_emb emb]
  simpa [Function.comp_def,boxJac] using ch

end Persist

end PlasmaLean.Circular.Construction.Flow

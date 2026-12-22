/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocal

/-! # The core divergence theorem by translation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def flux (i : CurvedFace) (Y : Space → Space) (q : AnglePoint) :=
  i.area q * inner ℝ (Y (i.toTestFace.map q)) (i.N q)

theorem core_gauss (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) {Y : Space → Space} (c : ContDiff ℝ 1 Y) :
    (∫ x in core i.R i.z, fieldDiv Y x) = - ∫ q, flux i Y q ∂cellMeasure := by
  let P (j : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) j ∘ Y
  have p (j) : ContDiff ℝ 1 (P j) := (EuclideanSpace.proj j).contDiff.comp c
  let g := fun (j : Fin 3) (x : Space) => fderiv ℝ (P j) x (coordVec j)
  have dg (x) : fieldDiv Y x = ∑ j, g j x := by
    unfold fieldDiv divOp
    apply Finset.sum_congr rfl
    intro j _
    unfold g P
    rw [fderiv_comp x (EuclideanSpace.proj j).differentiableAt
      (c.differentiable one_ne_zero x),ContinuousLinearMap.fderiv]
    rfl
  have ig (j) : IntegrableOn (g j) (core i.R i.z) := by
    have cg : Continuous (g j) :=
      ((p j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (cg.continuousOn.integrableOn_compact cp).mono_set subset_closure
  let f := fun (j : Fin 3) (q : AnglePoint) =>
    i.area q * (P j (i.toTestFace.map q) * inner ℝ (coordVec j) (-i.N q))
  have fi (j) : Integrable (f j) cellMeasure :=
    cell_integrable ((jac_cont i.toClockFace).mul
      (((p j).continuous.comp i.ak.continuous).mul (continuous_const.inner i.cn.neg)))
  simp_rw [dg]
  rw [integral_finsetSum _ (fun j _ => ig j)]
  have e (j) : (∫ x in core i.R i.z, g j x) = ∫ q, f j q ∂cellMeasure :=
    translate_boundary i out axis cp (p j) (coordVec j)
  simp_rw [e]
  rw [← integral_finsetSum _ (fun j _ => fi j),← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  simp [f,P,flux,coordVec,PiLp.inner_apply,
    Fin.sum_univ_three]
  ring

theorem exterior_gauss (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) {Y : Space → Space} (c : ContDiff ℝ 1 Y)
    (k : HasCompactSupport Y) :
    (∫ x in (core i.R i.z)ᶜ, fieldDiv Y x) = ∫ q, flux i Y q ∂cellMeasure := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have iy := integrable_fieldDiv c k.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have h := integral_add_compl op.measurableSet iy
  rw [core_gauss i out axis cp c,integral_fieldDiv_eq_zero c k] at h
  linarith

end SmoothBoundary

end PlasmaLean.Circular.CoilControl

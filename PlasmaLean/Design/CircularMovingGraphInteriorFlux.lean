/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorFlux
public import PlasmaLean.Design.CircularMovingPulledShape

/-! # Interior and shell transport by an ambient graph displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace



variable {V B : Space → Space} {φ : Space → ℝ} {g h : Label}

private theorem triple_work (i : CurvedFace) {T : Space → Space} {W : Plane → Plane}
    (cv : ContDiff ℝ 2 V) (ct : Continuous (T ∘ i.toTestFace.map))
    (et : ∀ q, fderiv ℝ i.toTestFace.map q (W q) = T (i.toTestFace.map q))
    (eb : ∀ q, B (i.toTestFace.map q) = T (i.toTestFace.map q))
    (ev : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = g q) (cφ : ContDiff ℝ 2 φ) :
    (∫ q, flux i (fun y => cross (cross (V y) (B y)) (gradient φ y)) q ∂cellMeasure) =
      -shapeWork i T g (gradient φ) := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cg : Continuous g := by
    rw [← funext ev]
    exact (cv.continuous.comp i.ak.continuous).inner i.cn
  have cp : Continuous (gradient φ ∘ i.toTestFace.map) :=
    (gradient_test cφ).1.continuous.comp i.ak.continuous
  have triple (u t w n : Space) :
      ⟪cross (cross u t) w,n⟫ = ⟪t,n⟫ * ⟪w,u⟫ - ⟪u,n⟫ * ⟪w,t⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  erw [shapeWork,cell_eq ((ca.mul cg).mul (cp.inner ct)),← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  have perp : ⟪T (i.toTestFace.map q),i.N q⟫ = 0 := by
    rw [← et,i.normal]
  simp only [SmoothBoundary.flux,Pi.mul_apply,triple,eb,perp,ev,Function.comp_apply]
  ring

private theorem cross_div_test (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 2 B)
    (cφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (fun y => cross (cross (V y) (B y)) (gradient φ y)) ∧
    (fun x => ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
      fieldDiv (fun y => cross (cross (V y) (B y)) (gradient φ y)) := by
  have ca : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    ((crossBilinear.contDiff.comp cv).clm_apply cb).of_le (by norm_num)
  obtain ⟨cg,z⟩ := gradient_test cφ
  refine ⟨(crossBilinear.contDiff.comp ca).clm_apply cg,?_⟩
  funext x
  rw [curl_div_pair ca cg,show fieldCurl (gradient φ) x = 0 from z x,inner_zero_left,sub_zero]

/-- The graph curl realizes the core contribution to shape work. -/
theorem graph_interior_flux (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 2 B)
    (eb : ∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (ev : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = g q)
    (cφ : ContDiff ℝ 2 φ) :
    (∫ x in core i.R i.z, ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
      shapeWork i i.X g (gradient φ) := by
  obtain ⟨c,d⟩ := cross_div_test cv cb cφ
  rw [d,core_gauss i out axis cp c,triple_work i cv i.ax.continuous i.components.1 eb ev cφ,
    neg_neg]

/-- The opposite shell orientations give the difference of the two shape works. -/
theorem graph_shell_flux (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 2 B)
    (ei : ∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (eo : ∀ q, B (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (vi : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = g q)
    (vo : ∀ q, ⟪V (o.toTestFace.map q),o.N q⟫ = h q)
    (cφ : ContDiff ℝ 2 φ) :
    (∫ x in core o.R o.z \ core i.R i.z,
      ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
      shapeWork o o.X h (gradient φ) - shapeWork i i.Y g (gradient φ) := by
  obtain ⟨c,d⟩ := cross_div_test cv cb cφ
  rw [d,shell_gauss i o oi oo ci co axis nest c,
    triple_work i cv i.ay.continuous i.components.2 ei vi cφ,
    triple_work o cv o.ax.continuous o.components.1 eo vo cφ]
  ring

/-- The exterior contribution in the same work convention as the bounded regions. -/
theorem graph_exterior_work (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (cb : ContDiff ℝ 2 B)
    (eb : ∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (ev : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = g q)
    (cφ : ContDiff ℝ 2 φ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
      -shapeWork i i.Y g (gradient φ) := by
  have ca : ContDiff ℝ 2 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  have k : HasCompactSupport (fun y => cross (V y) (B y)) := by
    refine kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear (V x) _ = _
    rw [hx,map_zero]
    rfl
  rw [i.curl_pair out axis cp ca k cφ,triple_work i cv i.ay.continuous i.components.2 eb ev cφ]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow

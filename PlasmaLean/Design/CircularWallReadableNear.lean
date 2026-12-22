/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReadable

/-! # Local normal coordinates for nearby first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology
namespace CurvedFace

theorem readable_near (i : CurvedFace) {a d : ℝ} (pa : 0 < a) (pd : 0 < d) (q : Plane) :
    ∀ᶠ u : Plane × Perturbation in 𝓝 (q,0), i.readable a d u.1 u.2 := by
  obtain ⟨D,an,left,right,id⟩ := i.tube_inverse q
  have zero : D (i.toTestFace.map q) = (0,q) := by
    simpa [tube,ray] using left.self_of_nhds
  let y := fun u : Plane × Perturbation => i.toTestFace.map u.1 + u.2.1
  let L := fun u : Plane × Perturbation => fderiv ℝ i.toTestFace.map u.1 + u.2.2
  have cy : Continuous y := (i.ak.continuous.comp continuous_fst).add continuous_snd.fst
  have cl : Continuous L := (i.ak.fderiv.continuous.comp continuous_fst).add continuous_snd.snd
  have ey : y (q,0) = i.toTestFace.map q := by simp [y]
  have el : L (q,0) = fderiv ℝ i.toTestFace.map q := by simp [L]
  have ty : Tendsto y (𝓝 (q,0)) (𝓝 (i.toTestFace.map q)) := ey ▸ cy.tendsto (q,0)
  have dy : ContinuousAt (D ∘ y) (q,0) :=
    (show ContinuousAt D (y (q,0)) by rw [ey]; exact an.continuousAt).comp cy.continuousAt
  have da : ContinuousAt (fderiv ℝ D ∘ y) (q,0) := by
    apply ContinuousAt.comp _ cy.continuousAt
    rw [ey]
    exact (show ContDiffAt ℝ 1 D _ from an.contDiffAt).continuousAt_fderiv one_ne_zero
  have dist : ∀ᶠ u in 𝓝 (q,0), dist (D (y u)) ((0:ℝ),u.1) < a := by
    have c := dy.dist (continuousAt_const (y := (0:ℝ)) |>.prodMk continuousAt_fst)
    exact c.eventually (gt_mem_nhds (by simpa [ey,zero] using pa))
  have ht : ∀ᶠ u in 𝓝 (q,0), |(D (y u)).1| < d :=
    dy.fst.abs.eventually (gt_mem_nhds (by simpa [ey,zero] using pd))
  have radial : (ContinuousLinearMap.fst ℝ ℝ Plane).comp
      ((fderiv ℝ D (i.toTestFace.map q)).comp (fderiv ℝ i.toTestFace.map q)) = 0 := by
    have eq : (fun p => (D (i.toTestFace.map p)).1) =ᶠ[𝓝 q] fun _ => 0 := by
      have c : ContinuousAt (fun p : Plane => ((0:ℝ),p)) q := by fun_prop
      filter_upwards [c.eventually left] with p hp
      simpa only [tube,ray,zero_smul,add_zero] using congrArg Prod.fst hp
    have diff := (an.differentiableAt.hasFDerivAt.comp q
      (i.ak q trivial).differentiableAt.hasFDerivAt).fst
    exact diff.unique ((hasFDerivAt_const (0:ℝ) q).congr_of_eventuallyEq eq)
  have cr := (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ Plane)).clm_comp
    (da.clm_comp cl.continuousAt)
  have rad := cr.norm.eventually (gt_mem_nhds (a := d/2) (by
    simpa [ey,el,radial] using half_pos pd))
  have der := ((continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ Plane)).clm_comp
    (da.clm_comp cl.continuousAt)).sub (continuousAt_const (y := ContinuousLinearMap.id ℝ Plane))
  have bd := der.norm.eventually (gt_mem_nhds (a := (1/2:ℝ)) (by simp [ey,el,id]))
  filter_upwards [ty.eventually an.eventually_analyticAt,ty.eventually right.eventually_nhds,
    dist,ht,rad,bd] with u hu hru du tu ru bu
  exact ⟨D,hu,hru,du,tu,ru,bu⟩

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAutomaticGraph

/-! # Normal speed of a moving surface -/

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

theorem CurvedFace.normal_rate (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space}
    (m : SmoothPath Φ) (q : Plane) :
    graphRate (i.closestHeight Φ) q =
      inner ℝ (deriv (fun s => Φ s (i.toTestFace.map q)) 0) (-i.N q) := by
  let X := fun s => Φ s (i.toTestFace.map q)
  have x0 : X 0 = i.toTestFace.map q := m.start _
  have cx : ContDiff ℝ 2 X := m.forward.comp (contDiff_id.prodMk contDiff_const)
  have dx := (cx.differentiable (by norm_num) 0).hasDerivAt
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  let P := D ∘ X
  have p0 : P 0 = (0,q) := by
    simpa [P,x0,tube,ray] using left.self_of_nhds
  have dp : HasDerivAt P (deriv P 0) 0 :=
    ((show DifferentiableAt ℝ D (X 0) by rw [x0]; exact an.differentiableAt).comp 0
      dx.differentiableAt).hasDerivAt
  have eq : i.tube ∘ P =ᶠ[𝓝 (0:ℝ)] X := by
    have t : Tendsto X (𝓝 0) (𝓝 (i.toTestFace.map q)) := x0 ▸ dx.continuousAt.tendsto
    exact t.eventually right
  have de := ((i.tube_analytic i.normal_analytic (P 0) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 dp).congr_of_eventuallyEq eq.symm
  have vel := de.deriv
  rw [p0,i.tube_deriv i.normal_analytic] at vel
  change _ = inner ℝ (deriv X 0) _
  rw [vel,inner_add_left,inner_neg_right,i.normal,neg_zero,zero_add,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_neg,i.unit,one_pow,mul_one]
  let H := Function.uncurry (i.closestHeight Φ)
  obtain ⟨c,_,localEq⟩ := i.closest_local m q
  have t : Tendsto (fun s : ℝ => (((P s).2,s),(P s).1)) (𝓝 0) (𝓝 ((q,0),0)) := by
    have e := (dp.continuousAt.snd.prodMk_nhds continuousAt_id).prodMk_nhds dp.continuousAt.fst
    simpa [p0] using e
  have ep : (fun s => (P s).1) =ᶠ[𝓝 (0:ℝ)] (H ∘ fun s => ((P s).2,s)) := by
    filter_upwards [t.eventually localEq,eq] with s hs e
    exact hs.mp ⟨i.toTestFace.map q,mem_range_self q,e.symm⟩
  have dh : HasFDerivAt H (fderiv ℝ H (q,0)) (q,0) := (c.differentiableAt one_ne_zero).hasFDerivAt
  have dh' : HasFDerivAt H (fderiv ℝ H (q,0)) ((P 0).2,0) := by rw [p0]; exact dh
  have d1 : HasDerivAt (fun s => (P s).1) (deriv P 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt 0 dp
  have d2 : HasDerivAt (fun s => (P s).2) (deriv P 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt 0 dp
  have ed := d1.unique ((dh'.comp_hasDerivAt (f := fun s => ((P s).2,s)) 0 (d2.prodMk (hasDerivAt_id' 0))).congr_of_eventuallyEq ep)
  have dz := dh'.comp_hasDerivAt (f := fun s => ((P s).2,(0:ℝ))) 0 (d2.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have ez : H ∘ (fun s => ((P s).2,(0:ℝ))) = fun _ => 0 :=
    funext fun s => (i.closest_local m (P s).2).2.1
  rw [ez] at dz
  have vanish := dz.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have time := dh.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id' 0))
  rw [ed,show ((deriv P 0).2,(1:ℝ)) = ((deriv P 0).2,0) + ((0,1):Plane × ℝ) by simp,
    map_add,vanish,zero_add]
  exact time.deriv

end Persist

end PlasmaLean.Circular.Construction.Flow

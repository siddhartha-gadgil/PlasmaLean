/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstruction

/-! # A smooth periodic deformation in a graph band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

theorem deform_graph {f : ℝ → ℝ} {Y Z : ℝ → Plane} {r : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ay : AnalyticOnNhd ℝ Y univ) (az : AnalyticOnNhd ℝ Z univ)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (dz : ∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band f r) (mz : ∀ t, Z t ∈ band f r) :
    ∃ H : Plane → Plane, ContDiff ℝ 2 H ∧
      (∀ s t, H (s,t+2*π) = H (s,t) + ((2*π,0):Plane)) ∧
      (∀ s t, H (s,t) ∈ band f r) ∧ (∀ t, H (0,t) = Y t) ∧ ∀ t, H (1,t) = Z t := by
  let w := fun s : ℝ => (1-cos (π*s))/2
  let X := fun q : Plane => (1-w q.1)*(Y q.2).1 + w q.1*(Z q.2).1
  let D := fun (U : ℝ → Plane) t => (U t).2 - f (U t).1
  let H := fun q : Plane =>
    (X q,f (X q) + ((1-w q.1)*D Y q.2 + w q.1*D Z q.2))
  have px (s t) : X (s,t+2*π) = X (s,t)+2*π := by
    simp only [X,dy,dz,Prod.fst_add]
    ring
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · have cf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun t => (af t trivial).contDiffAt
    have cy : ContDiff ℝ 2 Y := contDiff_iff_contDiffAt.mpr fun t => (ay t trivial).contDiffAt
    have cz : ContDiff ℝ 2 Z := contDiff_iff_contDiffAt.mpr fun t => (az t trivial).contDiffAt
    have cw : ContDiff ℝ 2 w := by unfold w; fun_prop
    have cx : ContDiff ℝ 2 X := by unfold X; fun_prop
    unfold H D
    fun_prop
  · intro s t
    simp [H,D,px,dy,dz,pf _]
  · intro s t
    change |f (X (s,t)) + ((1-w s)*D Y t + w s*D Z t) - f (X (s,t))| < r
    rw [add_sub_cancel_left]
    have hw : 0 ≤ w s := by unfold w; linarith [cos_le_one (π*s)]
    have hu : w s ≤ 1 := by unfold w; linarith [neg_one_le_cos (π*s)]
    have hy : D Y t ∈ Ioo (-r) r := abs_lt.mp (my t)
    have hz : D Z t ∈ Ioo (-r) r := abs_lt.mp (mz t)
    exact abs_lt.mpr ((convex_Ioo (-r) r) hy hz (sub_nonneg.mpr hu) hw (sub_add_cancel _ _))
  · intro t
    simp [H,X,w,D]
  · intro t
    simp [H,X,w,D]

end PlasmaLean.Circular.Construction.Flow.Persist

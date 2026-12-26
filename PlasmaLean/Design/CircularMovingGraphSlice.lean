/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPrimitive

/-! # Continuing scalar potentials to the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open scoped Manifold
open Metric
variable {u : Space → ℝ} {W : Space → Space}

variable (i : CurvedFace)

def Slice (U : Set Space) (x : Space) :=
  ∃ (q : Plane) (S : Set ℝ), i.toTestFace.map q = x ∧ Convex ℝ S ∧
    0 ∈ closure S ∧ ∀ᶠ p in 𝓝 ((0:ℝ),q), (i.tube p ∈ U ↔ p.1 ∈ S)

theorem slice_patch {x : Space} (slice : Slice i U x) (op : IsOpen U)
    (du : ∀ p ∈ U, HasFDerivAt u (innerSL ℝ (W p)) p) (cw : ContDiff ℝ 1 W) :
    ∃ f : Space → ℝ, ContDiffAt ℝ 1 f x ∧ ∀ᶠ y in 𝓝 x, y ∈ U → f y = u y := by
  obtain ⟨q,S,rfl,cv,cl,near⟩ := slice
  have cu : ContDiffOn ℝ 1 u U := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) op).mpr
    refine ⟨fun x hx => (du x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_zero.mpr
    exact ((innerSL ℝ).continuous.comp_continuousOn cw.continuous.continuousOn).congr
      (fun x hx => (du x hx).fderiv)
  obtain ⟨r,pr,h⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨a,ha,da⟩ := Metric.mem_closure_iff.mp cl r pr
  have aq : (a,q) ∈ ball ((0:ℝ),q) r := by
    simpa [mem_ball,Prod.dist_eq,max_lt_iff,pr] using da
  have inside := (h aq).mpr ha
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using left.self_of_nhds
  let E := fun y => (a,(D y).2)
  let A := i.tube ∘ E
  have ce : ContDiffAt ℝ 1 E (i.toTestFace.map q) :=
    contDiffAt_const.prodMk an.contDiffAt.snd
  have ca : ContDiffAt ℝ 1 A (i.toTestFace.map q) :=
    (i.tube_analytic i.normal_analytic).contDiff.contDiffAt.comp _ ce
  have m : A (i.toTestFace.map q) ∈ U := by simpa [A,E,base] using inside
  refine ⟨fun y => u (A y) + primitiveSegment W (A y,y),
    ((cu.contDiffAt (op.mem_nhds m)).comp _ ca).add
      ((primitiveSegment_regular cw).contDiffAt.comp _ (ca.prodMk contDiffAt_id)),?_⟩
  filter_upwards [right,an.continuousAt.eventually (ball_mem_nhds (x := D (i.toTestFace.map q)) pr),
    ce.continuousAt.eventually (isOpen_ball.mem_nhds
      (show E (i.toTestFace.map q) ∈ ball ((0:ℝ),q) r by simpa [E,base] using aq))]
    with y ey dy hy iy
  rw [base] at dy
  have my := (h dy).mp (ey.symm ▸ iy : i.tube (D y) ∈ U)
  rw [segment_primitive du cw.continuous,add_sub_cancel]
  intro t ht
  have ne := sub_nonneg.mpr ht.2
  have sum : 1-t+t=1 := by ring
  have bound := convex_ball ((0:ℝ),q) r hy dy ne ht.1 sum
  have member := (h bound).mpr (cv ha my ne ht.1 sum)
  convert member using 1
  conv_lhs => arg 2; arg 2; lhs; rw [← ey]
  unfold A E CurvedFace.tube CurvedFace.ray
  simp only [Function.comp_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    ← add_smul,sum,one_smul]
  module

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeLocal
public import PlasmaLean.Design.CircularMovingGraphSidePatch

/-! # Inward averaging cones at the two interfaces -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth



open AmbientShift.Cone
variable {U V : Set Space} {x : Space}

private theorem side_compl (h : Side U x) : Side Uᶜ x := by
  obtain ⟨d,cd,⟨w,pw,dw⟩,e⟩ := h
  refine ⟨fun z => -d z,cd.neg,⟨-w,by rwa [norm_neg],?_⟩,?_⟩
  · erw [fderiv_neg,neg_apply,map_neg,neg_neg]
    exact dw
  filter_upwards [e] with y h
  exact ⟨fun m => neg_nonneg.mpr (le_of_not_gt (mt h.2 m)),fun m u => (neg_pos.mp m).not_ge (h.1 u)⟩

private theorem side_inter (h : Side U x) (m : V ∈ 𝓝 x) : Side (U ∩ V) x := by
  obtain ⟨d,cd,p,e⟩ := h
  refine ⟨d,cd,p,?_⟩
  filter_upwards [e,m] with y h hy
  exact ⟨fun u => h.1 u.1,fun u => ⟨h.2 u,hy⟩⟩

theorem core_side (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    Side (core i.R i.z) (i.toTestFace.map q) := by
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using left.self_of_nhds
  let d := fun x => -(D x).1
  have cd : ContDiffAt ℝ 1 d (i.toTestFace.map q) := an.contDiffAt.fst.neg
  let w := (1/2:ℝ) • i.N q
  have pw : ‖w‖ < 1 := by norm_num [w,norm_smul,i.unit]
  refine ⟨d,cd,⟨w,pw,?_⟩,?_⟩
  · let L := fun t : ℝ => i.toTestFace.map q + t • w
    have dl : HasDerivAt L w 0 := by
      simpa [L] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (i.toTestFace.map q)
    have atL : L 0 = i.toTestFace.map q := by simp [L]
    have u := ((show DifferentiableAt ℝ d (L 0) by rw [atL]; exact cd.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt 0 dl
    rw [atL] at u
    have e : d ∘ L =ᶠ[𝓝 0] fun t => t * (1/2:ℝ) := by
      have a : Tendsto (fun t : ℝ => (-(t*(1/2)),q)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
        simpa using (show Continuous (fun t : ℝ => (-(t*(1/2)),q)) by fun_prop).tendsto 0
      filter_upwards [a.eventually left] with t ht
      have eq : L t = i.tube (-(t*(1/2)),q) := by
        simp [L,w,CurvedFace.tube,CurvedFace.ray,smul_smul]
      simp only [Function.comp_apply,d,eq,ht,neg_neg]
    rw [u.unique (((hasDerivAt_id' (0:ℝ)).mul_const (1/2:ℝ)).congr_of_eventuallyEq e)]
    norm_num
  · have a := an.continuousAt
    rw [ContinuousAt,base] at a
    filter_upwards [a.eventually (tube_sides i oi q),right] with y h hy
    rw [hy] at h
    exact ⟨fun m => neg_nonneg.mpr ((h.1.mp m).le),fun m => h.1.mpr (neg_pos.mp m)⟩

theorem exterior_side (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    Side (core i.R i.z)ᶜ (i.toTestFace.map q) := side_compl (core_side i oi q)

theorem shell_sides (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    (∀ q, Side (core o.R o.z \ core i.R i.z) (i.toTestFace.map q)) ∧
    (∀ q, Side (core o.R o.z \ core i.R i.z) (o.toTestFace.map q)) := by
  rw [sdiff_eq]
  constructor
  · intro q
    rw [inter_comm]
    apply side_inter (exterior_side i oi q)
    have op : IsOpen (core o.R o.z) :=
      o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
    apply op.mem_nhds
    apply nest
    rw [i.closure_core_eq oi]
    exact Or.inr (mem_range_self q)
  · intro q
    apply side_inter (core_side o oo q)
    exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
      (show o.toTestFace.map q ∈ (closure (core i.R i.z))ᶜ from fun h =>
        pathComponentIn_subset (nest h) (mem_range_self q))) (compl_subset_compl.mpr subset_closure)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveResponse
public import TauCeti.Analysis.Normed.Module.Ball

/-! # Common compact windows for all three physical regions -/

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

open AmbientShift Metric
open scoped Pointwise

private theorem side_open (U : Set Space) : IsOpen {x | Cone.Side U x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨d,c,⟨w,p,h⟩,s⟩ := hx
  have a : ContinuousAt (fun y => fderiv ℝ d y w) x :=
    (c.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [c.eventually (by simp),a.eventually (lt_mem_nhds h),s.eventually_nhds]
    with y cy hy sy
  exact ⟨d,cy,⟨w,p,hy⟩,sy⟩

private theorem side_off {U : Set Space} {x : Space} (h : Uᶜ ∈ 𝓝 x) : Cone.Side U x := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) 0 : Space →L[ℝ] ℝ)
  let d := fun y => L y - (L x + 1)
  have c : ContDiff ℝ 1 d := L.contDiff.sub contDiff_const
  refine ⟨d,c.contDiffAt,⟨(1/2:ℝ) • coordVec 0,?_,?_⟩,?_⟩
  · norm_num [norm_smul,coordVec]
  · rw [show fderiv ℝ d x = L from (L.hasFDerivAt.sub_const _).fderiv]
    norm_num [L,coordVec]
  have p : d x < 0 := by simp [d]
  filter_upwards [h,c.continuous.continuousAt.eventually (gt_mem_nhds p)] with y hy py
  exact ⟨fun m => False.elim (hy m),fun m => False.elim ((not_lt_of_ge py.le) m)⟩

private theorem compact_window {F O : Set Space} (cp : IsCompact F)
    (op : IsOpen O) (inc : F ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (F + δ • closedBall (0 : Space) 1) ∧
      F ⊆ interior (F + δ • closedBall (0 : Space) 1) ∧
      F + δ • closedBall (0 : Space) 1 ⊆ O := by
  obtain ⟨δ,p,b⟩ := cp.exists_cthickening_subset_open op inc
  refine ⟨δ,p,?_⟩
  rw [cp.add_smul_closedBall_eq_cthickening p.le]
  exact ⟨cp.cthickening,(self_subset_thickening p _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening),b⟩

/-- The two tangent frames remain independent on a common compact window.
A smaller compact window satisfies all three cone conditions and has a
complement in the active set compactly separated from both interfaces. -/
theorem active_windows (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {L : Set Space} (cp : IsCompact L) {P Q : AmbientShift}
    (pi : P.Translates i (1,0)) (po : P.Translates o (1,0))
    (qi : Q.Translates i (0,1)) (qo : Q.Translates o (0,1)) :
    ∃ K S V : Set Space, IsCompact K ∧ (∀ x ∈ K, P.angularNormal Q x ≠ 0) ∧
      IsCompact S ∧ S ⊆ interior K ∧
      (∀ x ∈ S, Cone.Side (core i.R i.z) x) ∧
      (∀ x ∈ S, Cone.Side (core o.R o.z \ core i.R i.z) x) ∧
      (∀ x ∈ S, Cone.Side (core o.R o.z)ᶜ x) ∧
      IsCompact V ∧ L \ S ⊆ V ∧ Disjoint V (range i.toTestFace.map ∪ range o.toTestFace.map) := by
  let F := range i.toTestFace.map ∪ range o.toTestFace.map
  have cf : IsCompact F := i.emb.periodicTorus.isCompact_range_torusMap.union
    o.emb.periodicTorus.isCompact_range_torusMap
  have nz : F ⊆ {x | P.angularNormal Q x ≠ 0} :=
    fun _ hx => hx.elim (pi.angularNormal_ne qi) (po.angularNormal_ne qo)
  have cn : Continuous (P.angularNormal Q) := (P.angularNormal_smooth Q).continuous
  obtain ⟨a,_,ck,fk,ne⟩ := compact_window cf (isOpen_ne_fun cn continuous_const) nz
  let K := F + a • closedBall (0:Space) 1
  let T := {x | Cone.Side (core i.R i.z) x} ∩
    {x | Cone.Side (core o.R o.z \ core i.R i.z) x} ∩
    {x | Cone.Side (core o.R o.z)ᶜ x}
  have ot : IsOpen T := ((side_open _).inter (side_open _)).inter (side_open _)
  obtain ⟨si,so⟩ := shell_sides i o oi oo nest
  have sub : F ⊆ T := by
    rintro _ (⟨q,rfl⟩ | ⟨q,rfl⟩)
    · refine ⟨⟨core_side i oi q,si q⟩,side_off ?_⟩
      rw [compl_compl]
      have op : IsOpen (core o.R o.z) :=
        o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
      apply op.mem_nhds
      apply nest
      rw [i.closure_core_eq oi]
      exact Or.inr (mem_range_self q)
    · refine ⟨⟨side_off ?_,so q⟩,exterior_side o oo q⟩
      exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
        (show o.toTestFace.map q ∈ (closure (core i.R i.z))ᶜ from fun h =>
          pathComponentIn_subset (nest h) (mem_range_self q))) (compl_subset_compl.mpr subset_closure)
  obtain ⟨b,_,cs,fs,h⟩ := compact_window cf (isOpen_interior.inter ot) (subset_inter fk sub)
  let S := F + b • closedBall (0:Space) 1
  exact ⟨K,S,L \ interior S,ck,fun _ m => ne m,cs,h.trans inter_subset_left,
    fun _ m => (h m).2.1.1,fun _ m => (h m).2.1.2,fun _ m => (h m).2.2,
    cp.diff isOpen_interior,fun _ m => ⟨m.1,fun x => m.2 (interior_subset x)⟩,
    disjoint_left.mpr fun _ m x => m.2 (fs x)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

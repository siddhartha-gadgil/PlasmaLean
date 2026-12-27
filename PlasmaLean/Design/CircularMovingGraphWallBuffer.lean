/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallRepair

/-! # Choosing a fixed buffer and absorbing the trace errors -/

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

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace

/-- A conducting boundary outside both pressure faces and inside the
region protected from current tubes. The radius is fixed before the
perturbation, so it need not be uniform in the winding geometry. -/
structure WallBuffer (o : CurvedFace) (K W : Set Space) : Prop where
  parallel : ∃ b : ℝ, 0 < b ∧ W = thickening b (closure (core o.R o.z))
  op : IsOpen W
  gap : closure (core o.R o.z) ⊆ W
  cp : IsCompact (closure W)
  inside : closure W ⊆ interior K

private theorem buffer_set {o : CurvedFace} (oo : o.Outward (core o.R o.z))
    {K V : Set Space} (ck : IsCompact K) (inc : closure (core o.R o.z) ⊆ interior K)
    (op : IsOpen V) (sv : range o.toTestFace.map ⊆ V) {b : ℝ} (pb : 0 < b) :
    ∃ (W : Set Space) (r : ℝ), r ∈ Ioo 0 b ∧ W = thickening r (closure (core o.R o.z)) ∧
      WallBuffer o K W ∧ closure (W \ core o.R o.z) ⊆ V := by
  have oc := o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  have covers : closure (core o.R o.z) ⊆ core o.R o.z ∪ V := by
    rw [o.closure_core_eq oo]
    exact union_subset_union_right _ sv
  have cc := ck.of_isClosed_subset isClosed_closure (inc.trans interior_subset)
  obtain ⟨a,pa,s⟩ := cc.exists_cthickening_subset_open
    ((oc.union op).inter isOpen_interior) (subset_inter covers inc)
  let r := min a (b/2)
  have pr : 0 < r := lt_min pa (half_pos pb)
  let W := thickening r (closure (core o.R o.z))
  have c : closure W ⊆ (core o.R o.z ∪ V) ∩ interior K :=
    (closure_minimal (thickening_subset_cthickening_of_le (min_le_left a (b/2)) _)
      isClosed_cthickening).trans s
  have sub := c.trans inter_subset_right
  refine ⟨W,r,⟨pr,lt_of_le_of_lt (min_le_right _ _) (half_lt_self pb)⟩,rfl,
    ⟨⟨r,pr,rfl⟩,isOpen_thickening,self_subset_thickening pr _,
      ck.of_isClosed_subset isClosed_closure (sub.trans interior_subset),sub⟩,?_⟩
  have ds := closure_minimal (show W \ core o.R o.z ⊆ closure W \ core o.R o.z from
    fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff oc)
  exact fun _ m => ((c (ds m).1).1).resolve_left (ds m).2

/-- In the pulled test formulation a fixed geometry only needs one
positive trace tolerance. Half-order control is quantitative too. -/
def StableLoads (m : CurvedFace → ℝ → ℝ) (i o : CurvedFace) (l : ℝ)
    (W : Set Space) (δ H : ℝ) : Prop :=
  ∀ {X Y U V : Plane → Space} {f g : Plane → ℝ} {E : ℝ},
    SmallTraces i o l X Y U V δ → ContDiff ℝ 1 f → Periodic f →
    ContDiff ℝ 1 g → Periodic g → PulledLoads i o (W \ core o.R o.z) X Y U V f g E →
    (1+m i l)*weightedRow i f f + (1+m o l)*weightedRow o g g ≤ E/2 ∧
    i.loadHalf f + o.loadHalf g ≤ H*E

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D K : Set Space}

theorem WallGap.buffer {m : CurvedFace → ℝ → ℝ}
    (s : WallGap m i o l) (r : ReferenceStack i o l μ p q U V D)
    (ck : IsCompact K) (inc : closure (core o.R o.z) ⊆ interior K)
    {b : ℝ} (pb : 0 < b) :
    ∃ (W : Set Space) (a δ H : ℝ), a ∈ Ioo 0 b ∧ W = thickening a (closure (core o.R o.z)) ∧
      WallBuffer o K W ∧ 0 < δ ∧ 0 < H ∧ StableLoads m i o l W δ H := by
  obtain ⟨Z,J,op,z,pj,gap⟩ := s r.oo r.nest r.dom.co
  obtain ⟨W,a,pa,eq,u,close⟩ := buffer_set r.oo ck inc op z pb
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨d,dp,go⟩ := r.oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos dp,half_lt_self dp⟩ 0).1⟩)
  have md := u.op.measurableSet.diff r.dom.oo.measurableSet
  have cd := u.cp.of_isClosed_subset isClosed_closure
    (closure_mono (show W \ core o.R o.z ⊆ W from sdiff_subset))
  have sd : W \ core o.R o.z ⊆ (core o.R o.z)ᶜ := fun _ h => h.2
  have sv : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ u.gap
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have near : range o.toTestFace.map ⊆ closure (W \ core o.R o.z) :=
    fun _ h => subset_closure ⟨sv h,disjoint_left.mp o.core_off.symm h⟩
  have vac := o.loadStokes_vacuum r.oo (r.nest (subset_closure axis)) r.dom.co md cd sd
    u.op sv Subset.rfl
  let η := (6*J)⁻¹
  have pe : 0 < η := by unfold η; positivity
  obtain ⟨δ,pδ,correct⟩ := i.repair o l r.oi r.oo axis r.nest r.dom.ci r.dom.co vac near pe
  refine ⟨W,a,δ,12*J,pa,eq,u,pδ,by positivity,?_⟩
  intro X Y A B f g E small cf pf cg pg moved
  let R := 6*E + 3*η*(i.loadHalf f + o.loadHalf g)
  obtain ⟨low,high⟩ := gap _ sd md cd close f g R (correct small cf pf cg pg moved)
  have bound : R ≤ 12*E := by
    have h := mul_le_mul_of_nonneg_left high (show 0 ≤ 3*η by positivity)
    rw [← mul_assoc,show 3*η*J = 1/2 by unfold η; field_simp; ring] at h
    unfold R at h ⊢
    linarith only [h]
  refine ⟨low.trans (by linarith only [bound]),?_⟩
  exact high.trans ((mul_le_mul_of_nonneg_left bound pj.le).trans_eq (by ring))

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

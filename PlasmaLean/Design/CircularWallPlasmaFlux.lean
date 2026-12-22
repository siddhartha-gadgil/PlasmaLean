/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovingIntegrable
public import PlasmaLean.Design.CircularWallPlasmaTestChange

/-! # Flux identities on the core and middle plasma regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric

open scoped ComplexConjugate

open MeasureTheory


open PhaseData

namespace CurvedFace

variable {Φ : ℝ → Space ≃ₜ Space} {U : Set Space} {Y : Space → Space}

private theorem open_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

private theorem boundary_sub (i : CurvedFace) (o : i.Outward (core i.R i.z)) :
    range i.toTestFace.map ⊆ closure (core i.R i.z) := by
  rw [i.closure_core_eq o]
  exact subset_union_right

private theorem common_domain {D : Set Space} (vac : VacuumField U Y) (sub : closure D ⊆ U)
    {F : Space → Space} (test : ClosedTest (closure D) F) :
    ∃ V : Set Space, IsOpen V ∧ closure D ⊆ V ∧ ContinuousOn (fun x => inner ℝ (Y x) (F x)) V := by
  obtain ⟨W,op,inc,c,_⟩ := test
  exact ⟨U ∩ W,vac.isOpen.inter op,subset_inter sub inc,
    (vac.contDiffOn.continuousOn.mono inter_subset_left).inner
      (c.continuousOn.mono inter_subset_right)⟩

theorem core_flux (i : CurvedFace) (h : SmoothPath Φ)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) (vac : VacuumField U Y)
    (sub : closure (core i.R i.z) ⊆ U) (no : NoThrough (core i.R i.z) (closure (core i.R i.z)) Y)
    (F : Space → Space) (test : ClosedTest (closure (core i.R i.z)) F) :
    (∫ x in core i.R i.z, inner ℝ (deriv (fun t => fieldPath Φ Y t x) 0) (F x)) =
      -i.surfaceRate Φ (fun x => inner ℝ (Y x) (F x)) := by
  obtain ⟨V,op,inc,c⟩ := common_domain vac sub test
  obtain ⟨v,lim,change⟩ := i.face_sweep h out axis op ((i.boundary_sub out).trans inc) c
  obtain ⟨ig,im⟩ := moving_integrable h cp op inc c
  apply tendsto_nhds_unique (plasma_test_change h i.open_core.measurableSet cp vac sub test no)
  apply lim.neg.congr'
  filter_upwards [change,im] with s ch is
  have e := integral_gain_loss i.open_core.measurableSet
    ((Φ s).isOpenMap _ i.open_core).measurableSet ch.1.1 ch.1.2 ig is
  rw [← neg_div,CurvedFace.change,← e,neg_sub]

theorem middle_flux (j i : CurvedFace) (h : SmoothPath Φ)
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z \ core j.R j.z))) (vac : VacuumField U Y)
    (sub : closure (core i.R i.z \ core j.R j.z) ⊆ U)
    (no : NoThrough (core i.R i.z \ core j.R j.z) (closure (core i.R i.z \ core j.R j.z)) Y)
    (F : Space → Space) (test : ClosedTest (closure (core i.R i.z \ core j.R j.z)) F) :
    (∫ x in core i.R i.z \ core j.R j.z, inner ℝ (deriv (fun t => fieldPath Φ Y t x) 0) (F x)) =
      j.surfaceRate Φ (fun x => inner ℝ (Y x) (F x)) -
        i.surfaceRate Φ (fun x => inner ℝ (Y x) (F x)) := by
  obtain ⟨V,op,inc,c⟩ := common_domain vac sub test
  have sj : range j.toTestFace.map ⊆ V := fun _ hx =>
    inc (subset_closure ⟨nest (j.boundary_sub oj hx),disjoint_left.mp j.core_off.symm hx⟩)
  have si : range i.toTestFace.map ⊆ V := fun _ hx =>
    inc (closure_sdiff ⟨i.boundary_sub oi hx,fun hn => disjoint_left.mp i.core_off (nest hn) hx⟩)
  have nd : core j.R j.z ⊆ core i.R i.z := subset_closure.trans nest
  obtain ⟨v,lj,cj⟩ := j.face_sweep h oj axis op sj c
  obtain ⟨w,li,ci⟩ := i.face_sweep h oi (nd axis) op si c
  obtain ⟨ig,im⟩ := moving_integrable h cp op inc c
  have md := i.open_core.measurableSet.diff j.open_core.measurableSet
  apply tendsto_nhds_unique (plasma_test_change h md cp vac sub test no)
  apply (lj.sub li).congr'
  filter_upwards [cj,ci,im] with s hj hi is
  rw [Set.image_sdiff (Φ s).injective] at is ⊢
  have e := shell_gain_loss j.open_core.measurableSet i.open_core.measurableSet
    ((Φ s).isOpenMap _ j.open_core).measurableSet ((Φ s).isOpenMap _ i.open_core).measurableSet
    nd (image_mono nd) hj.1.1 hj.1.2 hi.1.1 hi.1.2 ig is hj.2.1 hj.2.2
  rw [← sub_div,← neg_sub (i.change _ _),change,change,← e,neg_sub]

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

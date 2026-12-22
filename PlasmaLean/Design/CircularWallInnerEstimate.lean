/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusReady
public import PlasmaLean.Design.CircularWallAnnulusLow

/-! # The physical inner estimate for all sufficiently thin plasma annuli -/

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
namespace CurvedFace

theorem inner_estimate (j : CurvedFace) (oj : j.Outward (core j.R j.z)) {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ (i : CurvedFace) (L : ℝ), Ready j i L → closure (middleDomain j i) ⊆ V →
      InnerEstimate j i ε := by
  obtain ⟨s,A,ps,pa,inside⟩ := j.inward_direction oj (K := (∅ : Set Space)) isClosed_empty (by simp)
  obtain ⟨W,C,r,ow,sw,pc,pr,wide⟩ := j.annulus_cross oj
  obtain ⟨S,η,pη,get⟩ := j.inner_control (show 0 < max A C from pa.trans_le (le_max_left _ _)) pe
  obtain ⟨U,ou,su,low⟩ := j.annulus_low S pη
  refine ⟨W ∩ U,ow.inter ou,subset_inter sw su,?_⟩
  intro i L ready inc
  obtain ⟨_,oi,_,nest,_,_,_,reg⟩ := ready
  have sub (k : CurvedFace) (ok : k.Outward (core k.R k.z)) :
      range k.toTestFace.map ⊆ closure (core k.R k.z) := by
    rw [k.closure_core_eq ok]
    exact subset_union_right
  have a : range j.toTestFace.map ⊆ closure (middleDomain j i) := fun _ hx =>
    subset_closure ⟨nest (sub j oj hx),disjoint_left.mp j.core_off.symm hx⟩
  have b : range i.toTestFace.map ⊆ closure (middleDomain j i) := fun _ hx =>
    closure_sdiff ⟨sub i oi hx,fun hn => disjoint_left.mp i.core_off (nest hn) hx⟩
  have off := Disjoint.mono_left ((sub j oj).trans nest) i.core_off
  obtain ⟨h,B,ph,pb,loc⟩ := j.annulus_local i oj off.symm
  obtain ⟨loss,test⟩ := wide i a b (inc.trans inter_subset_left)
  obtain ⟨d,pd,sample⟩ := low i a b reg.1 (inc.trans inter_subset_right)
  obtain ⟨δ,K,pδ,pk,ctrl⟩ := get B s h r loss pb ps ph pr
  refine ⟨min d δ,K,lt_min pd pδ,pk,?_⟩
  intro Ψ Χ l E ok f g match' be ce sm
  have m := ok.motion g ce
  have en := m.nonneg
  obtain ⟨_,_,axis,_,_,pl,field,_⟩ := ok
  have md := (j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)).measurableSet
  have x := inside _ Subset.rfl md l pl field Ψ f (j.core_law f oj axis field)
  have nn : 0 ≤ normalizeCost l (magneticCost Ψ (l • j.X) (core j.R j.z)) := by
    unfold normalizeCost magneticCost
    positivity
  rw [match'] at x
  unfold OuterEstimate
  rw [match']
  exact ctrl Χ E (massAt i Χ) g en (massAt_nonneg i g)
    (sm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) en))
    (sample Χ l E m (sm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en)))
    (x.enlarge pa nn ps (le_max_left _ _) be) (loc Χ l E m)
    (cross_enlarge (test Χ l E m) en pr (le_max_right _ _))

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadOuter

/-! # Wall estimates for independent continuous normal heights -/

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

/-- Choose the annulus before the outer tolerance. The energy bounds require only
Cauchy inequalities for independent closed tests, with no smooth-path hypothesis. -/
theorem loadGap (j : CurvedFace) (oj : j.Outward (core j.R j.z)) {ε : ℝ} (pe : 0 < ε) :
    ∃ W : Set Space, IsOpen W ∧ range j.toTestFace.map ⊆ W ∧
    ∀ i : CurvedFace, i.Outward (core i.R i.z) → closure (core j.R j.z) ⊆ core i.R i.z →
    IsCompact (closure (middleDomain j i)) → closure (middleDomain j i) ⊆ W →
    ∀ τ : ℝ, 0 < τ →
    ∃ (V : Set Space) (K H : ℝ), IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ 0 < K ∧ 0 < H ∧
    ∀ D ⊆ (core i.R i.z)ᶜ, MeasurableSet D → IsCompact (closure D) → closure D ⊆ V →
    ∀ (Φ Ψ : Plane → ℝ) (L R : ℝ), 0 < L → LoadBounds j i Φ Ψ L R D →
      j.loadOuterEstimate Φ (normalizeCost L R) ε K ∧
      i.loadOuterEstimate Ψ (normalizeCost L R) τ H := by
  obtain ⟨s,A,ps,pa,inside⟩ := j.loadInward_direction oj (K := (∅ : Set Space)) isClosed_empty (by simp)
  obtain ⟨W,C,r,ow,sw,pc,pr,wide⟩ := j.loadAnnulus_cross oj
  obtain ⟨S,η,pη,get⟩ := j.loadInner_control (show 0 < max A C from pa.trans_le (le_max_left _ _)) pe
  obtain ⟨U,ou,su,low⟩ := j.loadAnnulus_low S pη
  refine ⟨W ∩ U,ow.inter ou,subset_inter sw su,?_⟩
  intro i oi nest cp inc τ pt
  have sub (k : CurvedFace) (ok : k.Outward (core k.R k.z)) :
      range k.toTestFace.map ⊆ closure (core k.R k.z) := by
    rw [k.closure_core_eq ok]
    exact subset_union_right
  have a : range j.toTestFace.map ⊆ closure (middleDomain j i) := fun _ hx =>
    subset_closure ⟨nest (sub j oj hx),disjoint_left.mp j.core_off.symm hx⟩
  have b : range i.toTestFace.map ⊆ closure (middleDomain j i) := fun _ hx =>
    closure_sdiff ⟨sub i oi hx,fun hn => disjoint_left.mp i.core_off (nest hn) hx⟩
  have off := Disjoint.mono_left ((sub j oj).trans nest) i.core_off
  obtain ⟨h,B,ph,pb,loc⟩ := j.loadAnnulus_local i oj off.symm
  obtain ⟨loss,test⟩ := wide i a b (inc.trans inter_subset_left)
  obtain ⟨d,pd,sample⟩ := low i a b cp (inc.trans inter_subset_right)
  obtain ⟨δ,K,pδ,pk,ctrl⟩ := get B s h r loss pb ps ph pr
  obtain ⟨V,H,ov,sv,ph',outer⟩ := j.loadOuter i oi off (lt_min pt (lt_min pd pδ))
  refine ⟨V,K,H,ov,sv,pk,ph',?_⟩
  intro D sd md cd vd Φ Ψ L R pl y
  have z := outer D sd md cd vd Φ Ψ L R pl y
  have hr := y.nonneg
  let E := normalizeCost L R
  have en : 0 ≤ E := by unfold E normalizeCost; positivity
  have m : LoadAnnulus j i Φ Ψ L E := by
    refine ⟨y.inner,y.outer,pl,en,?_⟩
    intro F t
    rw [show E * L^2 / (((2*π)⁻¹)^2) = R by unfold E normalizeCost; field_simp]
    exact y.middle F t
  have sm : i.loadMass Ψ ≤ min d δ * E :=
    z.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) en)
  have mc := (j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)).measurableSet
  have x := inside _ Subset.rfl mc L pl R hr Φ y.inner
    (fun A t _ => y.first A (test_restrict t _))
  refine ⟨ctrl Φ E (i.loadMass Ψ) y.inner en (i.loadMass_nonneg y.outer)
    (sm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) en))
    (sample Φ Ψ L E m (sm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en)))
    (x.enlarge pa en ps (le_max_left _ _) le_rfl) (loc Φ Ψ L E m)
    (loadCross_enlarge (test Φ Ψ L E m) en pr (le_max_right _ _)),?_,z.2.1,?_⟩
  · exact z.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en)
  · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) en)) z.2.2

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow

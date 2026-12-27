/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorFrozen
public import PlasmaLean.Design.CircularMovingGraphMovedTrace
public import PlasmaLean.Design.CircularMovingGraphAdmissibleLinear

/-! # Realization of arbitrary normal heights in the motion space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open MeasureTheory PhaseData Frequency CoilControl CoilControl.SmoothBoundary Metric Stress

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}


open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {H : Space → Space} {h k : Label}

/-- Realize one scalar height while leaving the other face fixed. -/
theorem RegularMove.height_lift (reg : RegularMove Ψ) (i o : CurvedFace)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (ch : ContDiff ℝ 1 h) (ph : Periodic h) :
    ∃ V : Space → Space, ContDiff ℝ 1 V ∧ HasCompactSupport V ∧
      (∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = h q) ∧
      ∀ q, V (movedPoint Ψ o q) = 0 := by
  have cl : IsClosed (range (movedPoint Ψ o)) := by
    change IsClosed (range (Ψ ∘ o.toTestFace.map))
    rw [range_comp]
    exact (o.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous).isClosed
  have sep : Disjoint (range (movedPoint Ψ o)) (range (movedPoint Ψ i)) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact disjoint_left.mp off.symm (mem_range_self x) ⟨y,Ψ.injective hy⟩
  have c : ContDiff ℝ 1 (fun q => h q • movedNormal Ψ i q) :=
    ch.smul ((reg.normal_smooth i).of_le (by norm_num))
  obtain ⟨V,cv,kv,dis,e⟩ := reg.trace i (n := 1) (by norm_num) c
    (fun p q eq => by rw [i.descends ph.first ph.second p q eq,movedNormal_descends Ψ i p q eq])
    cl sep
  refine ⟨V,cv,kv,?_,?_⟩
  · intro q
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,reg.normal_unit,one_pow,mul_one]
  intro q
  exact (notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp dis (mem_range_self q))).self_of_nhds

/-- Arbitrary C¹ periodic heights occur simultaneously as traces of an
admissible motion. A common ambient displacement suffices on both regions. -/
theorem arbitrary_height {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = Forms.torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = Forms.torusMap v.S v.w q)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (vac : VacuumField P H) (sub : K ⊆ P) (ej : j = jet K n H) (hc : ContinuousOn H K)
    (ch : ContDiff ℝ 1 h) (ph : Periodic h) (ck : ContDiff ℝ 1 k) (pk : Periodic k) :
    ∃ u : motions v H (movedNormal Ψ i) (movedNormal Ψ o) hc,
      u.val.1 = h ∧ u.val.2.1 = k := by
  have off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have a : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq ref.oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ m => pathComponentIn_subset (ref.nest (a m))
  obtain ⟨V,cv,_,pi,zo⟩ := reg.height_lift i o off ch ph
  obtain ⟨W,cw,_,po,zi⟩ := reg.height_lift o i off.symm ck pk
  have p₁ (r) : ⟪(V+W) (Forms.torusMap v.R v.z r),movedNormal Ψ i r⟫ = h r := by
    rw [← show movedPoint Ψ i = Forms.torusMap v.R v.z from funext mi,Pi.add_apply,zi,add_zero,pi]
  have p₂ (r) : ⟪(V+W) (Forms.torusMap v.S v.w r),movedNormal Ψ o r⟫ = k r := by
    rw [← show movedPoint Ψ o = Forms.torusMap v.S v.w from funext mo,Pi.add_apply,zo,zero_add,po]
  obtain ⟨Y,ext⟩ := exterior_frozen v reg ref axis mo eo vac sub ej (cv.add cw) p₂
  have a : Admissible v H (movedNormal Ψ i) (movedNormal Ψ o) (h,k,V+W,V+W,Y) :=
    ⟨ch,ph,ck,pk,cv.add cw,cv.add cw,p₁,p₁,p₂,ext⟩
  exact ⟨⟨_,a⟩,rfl,rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

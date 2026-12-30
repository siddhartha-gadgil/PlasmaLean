/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayPreserve

/-! # Local stress solutions and superposition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


abbrev MatrixField := Space → Space →ₗ[ℝ] Space

structure Solves (S : MatrixField) (f : Space → Space) : Prop where
  smooth : ∀ v, ContDiff ℝ ∞ (fun x => S x v)
  symmetric : ∀ x v w, ⟪S x v,w⟫ = ⟪v,S x w⟫
  div : ∀ x v, fieldDiv (fun z => S z v) x = -⟪f x,v⟫

/-- Compact containment permits sums and integration by parts with no
boundary regularity assumption. -/
def Resolves (U : Set Space) (f : Space → Space) :=
  ∃ (S : MatrixField) (K : Set Space), Solves S f ∧ IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, S x = 0

variable {S T : MatrixField} {f g : Space → Space} {U V : Set Space} {ψ : Space → ℝ}

theorem Solves.zero : Solves 0 0 where
  smooth _ := contDiff_const
  symmetric := by simp
  div := by simp [fieldDiv,divOp]

theorem Solves.add (a : Solves S f) (b : Solves T g) :
    Solves (S + T) (fun x => f x + g x) where
  smooth v := (a.smooth v).add (b.smooth v)
  symmetric x v w := by simp only [Pi.add_apply,LinearMap.add_apply,inner_add_left,
    inner_add_right,a.symmetric,b.symmetric]
  div x v := by
    have L := (a.smooth v).differentiable (by simp) x
    have R := (b.smooth v).differentiable (by simp) x
    have e : fieldDiv (fun z => (S + T) z v) x =
        fieldDiv (fun z => S z v) x + fieldDiv (fun z => T z v) x := by
      simp only [Pi.add_apply,LinearMap.add_apply,fieldDiv,fderiv_fun_add L R]
      simp [divOp,Finset.sum_add_distrib]
    rw [e,a.div,b.div,inner_add_left,neg_add]

theorem Solves.smul (a : Solves S f) (c : ℝ) :
    Solves (c • S) (fun x => c • f x) where
  smooth v := contDiff_const.smul (a.smooth v)
  symmetric := by
    intro x v w
    simp [a.symmetric,real_inner_smul_left,real_inner_smul_right]
  div x v := by
    have L := (a.smooth v).differentiable (by simp) x
    have e : fieldDiv (fun z => (c • S) z v) x =
        c * fieldDiv (fun z => S z v) x := by
      simp only [Pi.smul_apply,LinearMap.smul_apply,fieldDiv,
        (L.hasFDerivAt.fun_const_smul c).fderiv]
      simp [divOp,Finset.mul_sum]
    rw [e,a.div,real_inner_smul_left,mul_neg]

theorem Resolves.zero (U : Set Space) : Resolves U 0 :=
  ⟨0,∅,Solves.zero,isCompact_empty,empty_subset _,by simp⟩

theorem Resolves.add (h : Resolves U f) (k : Resolves U g) :
    Resolves U (fun y => f y + g y) := by
  obtain ⟨S,K,a,c,s,e⟩ := h
  obtain ⟨T,L,b,d,t,l⟩ := k
  refine ⟨S+T,K∪L,a.add b,c.union d,union_subset s t,?_⟩
  intro x hx
  rw [Pi.add_apply,e x (fun r => hx (Or.inl r)),l x (fun r => hx (Or.inr r)),zero_add]

theorem Resolves.smul (h : Resolves U f) (c : ℝ) : Resolves U (fun y => c • f y) := by
  obtain ⟨S,K,a,k,s,e⟩ := h
  exact ⟨c • S,K,a.smul c,k,s,fun x hx => by rw [Pi.smul_apply,e x hx,smul_zero]⟩

theorem Resolves.reverse (h : Resolves U (fun x => f x - g x)) :
    Resolves U (fun x => g x - f x) := by
  simpa only [neg_smul,one_smul,neg_sub] using h.smul (-1)

theorem Resolves.trans {l : Space → Space} (h : Resolves U (fun x => f x - g x))
    (k : Resolves U (fun x => g x - l x)) : Resolves U (fun x => f x - l x) := by
  simpa only [sub_add_sub_cancel] using h.add k

theorem Resolves.of_region (a : Anchor ψ) (h : Balanced f)
    (s : region (tsupport ψ) (tsupport f) ⊆ U) : Resolves U f := by
  obtain ⟨S,c,d,b,_,o⟩ := localized_stress a h
  exact ⟨S,_,⟨c,d,b⟩,compact_region a.compact.isCompact h.compact.isCompact,s,o⟩

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

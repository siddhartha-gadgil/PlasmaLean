/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditCollarPair

/-! # The outward-normal height map is a controlled global diffeomorphism -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open Frequency Forms Contract
open scoped ContDiff
namespace LiftAudit

variable {i o : CurvedFace} {V₁ V₂ : Set Space}

/-- All spatial derivatives through order fifteen, including order zero,
are controlled by one constant times the weighted Fourier norm. -/
def Controlled (a : Extension i V₁) (b : Extension o V₂) (C : ℝ) (x : SurfacePair) :=
  ∃ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + displacement a b x y) ∧ RegularMove Ψ ∧
    ContDiff ℝ 15 ⇑Ψ.symm ∧ EqOn Ψ id (a.K ∪ b.K)ᶜ ∧ Ψ '' V₁ = V₁ ∧ Ψ '' V₂ = V₂ ∧
    (∀ q, Ψ (i.toTestFace.map q) =
      i.toTestFace.map q + synthesis 19 x.1 q • (-i.N q)) ∧
    (∀ q, Ψ (o.toTestFace.map q) =
      o.toTestFace.map q + synthesis 19 x.2 q • (-o.N q)) ∧
    ∀ k ≤ 15, ∀ y, ‖iteratedFDeriv ℝ k (fun z => Ψ z - z) y‖ ≤ C * ‖x‖

/-- The small displacement argument works for *every* fixed pair of
jointly regular linear extensions with the given supports and traces. -/
theorem controlled (a : Extension i V₁) (b : Extension o V₂)
    (u : range i.toTestFace.map ⊆ V₁) (v : range o.toTestFace.map ⊆ V₂)
    (dis : Disjoint V₁ V₂) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:SurfacePair), Controlled a b C x := by
  have k := a.compact.union b.compact
  have c := smooth a b
  have r := c.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 15)
  have f := supported a b
  obtain ⟨C,p,t⟩ := uniform_bound (n:=15) c k f
  refine ⟨C,p,?_⟩
  filter_upwards [same_collars a b dis,graph_diffeo _ k f r,
    graph_orientation _ k r f] with x h g o'
  obtain ⟨Ψ,e,_⟩ := g
  have eq : ⇑Ψ = fun y => y + displacement a b x y := funext e
  have reg : RegularMove Ψ := by
    refine ⟨?_,?_,?_⟩
    · rw [eq]
      exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
    · rw [eq]
      exact fun y => (o' y).1
    · rw [eq]
      exact fun y => (o' y).2
  refine ⟨Ψ,e,reg,reg.backward,?_,eq.symm ▸ h.1,eq.symm ▸ h.2,?_,?_,?_⟩
  · intro y z
    rw [e,f _ _ z,add_zero,id_eq]
  · intro q
    rw [e,displacement_eq,a.trace,b.fix _ _ (fun z =>
      disjoint_left.mp dis (u (mem_range_self q)) (b.inside z)),add_zero]
  · intro q
    rw [e,displacement_eq,b.trace,a.fix _ _ (fun z =>
      disjoint_left.mp dis (a.inside z) (v (mem_range_self q))),zero_add]
  intro k j y
  rw [show (fun z => Ψ z - z) = displacement a b x by
    funext z
    rw [e,add_sub_cancel_left]]
  exact t k j x y

/-- The collars are given in advance. No connectedness condition on them
is needed. Each compact support is fixed before either height is chosen. -/
theorem psi (a : IsOpen V₁) (b : IsOpen V₂)
    (u : range i.toTestFace.map ⊆ V₁) (v : range o.toTestFace.map ⊆ V₂)
    (dis : Disjoint V₁ V₂) (p : ∀ a t, 0 < i.R a t) (q : ∀ a t, 0 < o.R a t) :
    ∃ (A : Extension i V₁) (B : Extension o V₂), ∃ C > (0:ℝ), ∃ η > (0:ℝ),
      ∀ x : SurfacePair, ‖x‖ < η → Controlled A B C x := by
  obtain ⟨A⟩ := normal_lift i a u p
  obtain ⟨B⟩ := normal_lift o b v q
  obtain ⟨C,h,m⟩ := controlled A B u v dis
  obtain ⟨η,r,t⟩ := Metric.mem_nhds_iff.mp m
  exact ⟨A,B,C,h,η,r,fun x e => t (by simpa [mem_ball] using e)⟩

end LiftAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

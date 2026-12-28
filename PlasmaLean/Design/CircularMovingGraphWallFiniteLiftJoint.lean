/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftCut

/-! # Simultaneous vector lifts across the two moving interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    {v : TraceVacuum l j A B G F} {H : Space → Space} {μ p q b : ℝ}
    {i o : CurvedFace} {U V D W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

private theorem surfaces (u : WallData v H μ p q b i o U V D W Ψ C) :
    range (movedPoint Ψ i) ⊆ W ∧ range (movedPoint Ψ o) ⊆ W ∧
      Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
  have hi : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq u.ref.oi]
    exact subset_union_right
  have ho : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq u.ref.oo]
    exact subset_union_right
  have k (x : Space) (hx : x ∈ closure (core o.R o.z)) : Ψ x ∈ W := by
    exact u.keep ▸ mem_image_of_mem Ψ (u.wall.gap hx)
  refine ⟨?_,?_,disjoint_left.mpr ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact k _ (subset_closure (u.ref.nest (hi (mem_range_self x))))
  · rintro _ ⟨x,rfl⟩
    exact k _ (ho (mem_range_self x))
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have h := u.ref.nest (hi (mem_range_self x))
  rw [← Ψ.injective hy] at h
  exact pathComponentIn_subset h (mem_range_self _)

/-- With both surfaces inside the same fixed wall, a common displacement
matches both graph labels exactly as vectors. -/
theorem joint (u : WallData v H μ p q b i o U V D W Ψ C) :
    ∃ M ≥ (0:ℝ), ∃ N ≥ (0:ℝ), ∀ f g : Label, Regular f → Regular g →
      ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧
        WallMotion i o Ψ W f g Z Z Z ∧
        (∀ q, Z (movedPoint Ψ i q) = f q • movedNormal Ψ i q) ∧
        (∀ q, Z (movedPoint Ψ o q) = g q • movedNormal Ψ o q) ∧
        ∀ y, ‖Z y‖ + ‖fderiv ℝ Z y‖ ≤ M * size 1 f + N * size 1 g := by
  obtain ⟨hi,ho,sep⟩ := surfaces u
  obtain ⟨M,pM,inner⟩ := single i u.reg
    (u.wall.op.inter (compact_surface Ψ o).isClosed.isOpen_compl)
    (subset_inter hi (disjoint_left.mp sep))
  obtain ⟨N,pN,outer⟩ := single o u.reg
    (u.wall.op.inter (compact_surface Ψ i).isClosed.isOpen_compl)
    (subset_inter ho (disjoint_left.mp sep.symm))
  refine ⟨M,pM,N,pN,fun f g hf hg => ?_⟩
  obtain ⟨X,cx,kx,sx,vx,bx⟩ := inner f hf
  obtain ⟨Y,cy,ky,sy,vy,by'⟩ := outer g hg
  have wi (q) : (X+Y) (movedPoint Ψ i q) = f q • movedNormal Ψ i q := by
    have h : movedPoint Ψ i q ∉ tsupport Y := fun k => (sy k).2 (mem_range_self _)
    rw [Pi.add_apply,vx,(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds,Pi.zero_apply,add_zero]
  have wo (q) : (X+Y) (movedPoint Ψ o q) = g q • movedNormal Ψ o q := by
    have h : movedPoint Ψ o q ∉ tsupport X := fun k => (sx k).2 (mem_range_self _)
    rw [Pi.add_apply,vy,(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds,Pi.zero_apply,zero_add]
  refine ⟨X+Y,cx.add cy,kx.add ky,?_,wi,wo,fun y => ?_⟩
  · have c : ContDiff ℝ 1 (X+Y) := (cx.add cy).of_le (by norm_num)
    have t : tsupport (X+Y) ⊆ W := (tsupport_add X Y).trans
      (union_subset (fun _ h => (sx h).1) (fun _ h => (sy h).1))
    refine ⟨c,c,c,t,?_,?_,?_,?_⟩ <;> intro a <;>
      simp only [wi,wo,real_inner_smul_left,real_inner_self_eq_norm_sq,u.reg.normal_unit,
        one_pow,mul_one]
  rw [Pi.add_apply,fderiv_add ((cx.differentiable (by norm_num)) y)
    ((cy.differentiable (by norm_num)) y)]
  exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    ((add_add_add_comm _ _ _ _).le.trans (add_le_add (bx y) (by' y)))

end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

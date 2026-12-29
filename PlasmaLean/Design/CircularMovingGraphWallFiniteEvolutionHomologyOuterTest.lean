/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterStatic

/-! # A shell test sharing the comparison velocity with the moving vacuum -/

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
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


variable (a : Ray (core v.S v.w) W R V δ N) (hs : s ∈ Ioo (-δ) δ)
    (h : Collar (core v.R v.z) (core v.S v.w) W m t (1+s))
include u a hs h

theorem same : EqOn (m.gap t) (R s) (range (Forms.torusMap v.S v.w)) := by
  intro x hx
  have e := (Faces.last u).subset hx
  exact (h.boundary e).trans (a.applied hs (frontier_subset_closure e)).symm

theorem static (b : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y) :
    Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R s) Y := by
  have i := same u a hs h
  refine ⟨Relative.allowed h.small (a.relative hs) i (outer_side u) v.dom.outer
    v.dom.oo v.dom.co u.wall.cp (subset_closure.trans u.gap) b.flux,?_⟩
  rw [← Relative.gap_same h.small (a.relative hs) i]
  exact b.orth

omit h in
theorem region_test (img : m.gap t '' core v.S v.w = R s '' core v.S v.w)
    (f : ContDiff ℝ 1 X) (d : EqOn X id (range (Forms.torusMap v.S v.w)))
    (k : EqOn (Jump.transported (1+s) 0 X ∘ m.gap t) 0 (closure (core v.R v.z))) :
    Test v W m t 0 (Jump.transported (1+s) 0 X) (spatialVelocity R s) := by
  refine ⟨fun _ _ => contDiffAt_const,fun _ _ => (Jump.transported_smooth _ _ f).contDiffAt,
    ?_,?_,?_,?_⟩
  · intro x _
    rw [spatialVelocity,a.rate hs]
    exact ((a.smooth.comp (a.charts _ hs).backward).of_le (by norm_num :
      (1:ℕ∞ω) ≤ 2)).contDiffAt
  · intro x
    have l : Jump.transported (1+s) 0 X (m.gap t (Forms.torusMap v.R v.z x)) = 0 :=
      k (frontier_subset_closure ((Faces.first u).subset (mem_range_self x)))
    exact ⟨0,by rw [map_zero,l,Pi.zero_apply,sub_self]⟩
  · intro x
    have e := (Faces.last u).subset (mem_range_self x)
    have q := mem_image_of_mem (m.gap t) e
    rw [(m.gap t).image_frontier,img,← (R s).image_frontier] at q
    obtain ⟨y,hy,eq⟩ := q
    have j := a.applied hs (frontier_subset_closure hy)
    have l : X y = y := d ((Faces.last u).symm.subset hy)
    refine ⟨0,?_⟩
    rw [map_zero,← eq,spatialVelocity,a.rate hs,
      Function.comp_apply,Homeomorph.symm_apply_apply,Jump.transported,j,sub_zero,
      inv_smul_smul₀ (a.scale _ hs).ne',l,a.identity (frontier_subset_closure hy),id,sub_self]
  intro x hx
  have e : (R s).symm x = x := (R s).symm_apply_eq.mpr ((a.charts _ hs).fixed hx).symm
  rw [spatialVelocity,a.rate hs,Function.comp_apply,e]
  exact image_eq_zero_of_notMem_tsupport (fun j => hx (a.supported j))

theorem test (f : ContDiff ℝ 1 X) (d : EqOn X id (range (Forms.torusMap v.S v.w)))
    (k : EqOn (Jump.transported (1+s) 0 X ∘ m.gap t) 0 (closure (core v.R v.z))) :
    Test v W m t 0 (Jump.transported (1+s) 0 X) (spatialVelocity R s) :=
  region_test u a hs (Relative.cell h.small (a.relative hs) (same u a hs h)) f d k

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

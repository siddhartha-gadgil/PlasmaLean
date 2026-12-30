/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepPrimitive

/-! # Curvature identities for the vertical flux primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {a : ℝ} {ρ : Cyl → ℝ} {q : Cyl}

def partialAt (f : Cyl → ℝ) (v : Cyl) (x : Cyl) := fderiv ℝ f x v

theorem cross {f : Cyl → ℝ} (c : ContDiffAt ℝ 2 f q) (v w : Cyl) :
    DifferentiableAt ℝ (partialAt f v) q ∧
    partialAt (partialAt f v) w q = partialAt (partialAt f w) v q := by
  have df := (c.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨df.clm_apply (differentiableAt_const _),?_⟩
  unfold partialAt
  rw [fderiv_clm_apply df (differentiableAt_const _),
      fderiv_clm_apply df (differentiableAt_const _)]
  simpa using c.isSymmSndFDerivAt (by simp) w v

theorem d_vertical (h : ∀ x ∈ tube a, ContDiffAt ℝ 2 ρ x) (m : q ∈ tube a)
    {v : Cyl} {z : ℝ → Cyl} {s : ℝ} (d : HasDerivAt z v s) (e : z s = q) :
    HasDerivAt (fun y => partialAt (vertical ρ) v (q.1,q.2.1,y))
      (deriv (ρ ∘ z) s) q.2.2 := by
  have c := vertical_smooth h m
  have eq : partialAt (vertical ρ) (0,0,1) =ᶠ[𝓝 q] ρ := by
    filter_upwards [(open_tube a).mem_nhds m] with x hx using (vertical_smooth h hx).2
  have law : partialAt (partialAt (vertical ρ) v) (0,0,1) q = deriv (ρ ∘ z) s := by
    rw [(cross c.1 v _).2,partialAt,eq.fderiv_eq]
    have hd := (h q m).differentiableAt (by norm_num)
    rw [← e] at hd ⊢
    exact (hd.hasFDerivAt.comp_hasDerivAt s d).deriv.symm
  rw [← law]
  have line : HasDerivAt (fun t : ℝ => (q.1,q.2.1,t)) ((0,0,1) : Cyl) q.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have dx := (cross c.1 v (0,0,1)).1.hasFDerivAt
  have d' := dx.comp_hasDerivAt q.2.2 line
  exact d'

theorem z_vertical (h : ∀ x ∈ tube a, ContDiffAt ℝ 2 ρ x) (m : q ∈ tube a)
    {v : Cyl} (z : v.2.2 = 0) (e : q.2.2 = 0) : partialAt (vertical ρ) v q = 0 := by
  have d := (vertical_smooth h m).1.differentiableAt (by norm_num)
  have line : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have hd : DifferentiableAt ℝ (vertical ρ) (q + (0:ℝ) • v) := by simpa
  have df := hd.hasFDerivAt.comp_hasDerivAt 0 line
  simpa [partialAt,Function.comp_def, vertical,e,z] using df.deriv.symm

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow

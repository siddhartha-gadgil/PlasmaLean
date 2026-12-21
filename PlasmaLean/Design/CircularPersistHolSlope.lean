/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHolBounds

/-! # Uniform tangent control for a lifted analytic curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

open Metric

theorem hol_slope {X : ℂ → Angles} {H I : ℝ → ℝ}
    (ax : ∀ t : ℝ, AnalyticAt ℂ X t)
    (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (real : ∀ t : ℝ, X t = embedPoint (H t,I t)) {D : ℝ} (pd : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, |z.im| < d →
      ‖deriv X z - embedPoint (deriv H z.re,deriv I z.re)‖ ≤ D := by
  have eq (t : ℝ) : deriv X t = embedPoint (deriv H t,deriv I t) := by
    have dx := (ax t).differentiableAt
    have rp := real_tangent (X := X) (fun s => by rw [real]; exact ⟨rfl,rfl⟩) t dx
    have dh : HasDerivAt H (deriv X t).1.re t := by
      have a : HasDerivAt (fun z => (X z).1) (deriv X t).1 (t:ℂ) := dx.hasDerivAt.fst
      apply a.real_of_complex.congr_of_eventuallyEq
      exact Eventually.of_forall fun s => by simp [real,embedPoint]
    have di : HasDerivAt I (deriv X t).2.re t := by
      have a : HasDerivAt (fun z => (X z).2) (deriv X t).2 (t:ℂ) := dx.hasDerivAt.snd
      apply a.real_of_complex.congr_of_eventuallyEq
      exact Eventually.of_forall fun s => by simp [real,embedPoint]
    rw [dh.deriv,di.deriv]
    exact Prod.ext (Complex.ext rfl rp.1) (Complex.ext rfl rp.2)
  let Y := fun z : ℂ => deriv X z + (z,0)
  have ay (t : ℝ) : AnalyticAt ℂ Y t :=
    (ax t).deriv.add (analyticAt_id.prod analyticAt_const)
  have py (z : ℂ) : Y (z+2*π) = Y z + ((2*π,0):Angles) := by
    have der : deriv X (z+2*π) = deriv X z := by
      rw [deriv,deriv,← fderiv_comp_add_right,funext per,fderiv_add_const]
    simp [Y,der,add_assoc,Prod.mk_add_mk]
  obtain ⟨d,_,p,_,bd⟩ := hol_bounds ay py (half_pos pd)
  refine ⟨min d (D/2),lt_min p (half_pos pd),?_⟩
  intro z hz
  obtain ⟨a,b⟩ := lt_min_iff.mp hz
  rw [← eq,← dist_eq_norm,← dist_add_right _ _ ((z,0):Angles)]
  refine (dist_triangle _ (Y z.re) _).trans ?_
  have w : dist (Y z.re) (deriv X z.re + (z,0)) ≤ D/2 := by
    rw [show Y z.re = deriv X z.re + ((z.re:ℂ),0) from rfl,dist_add_left,Prod.dist_eq]
    simp only [dist_self,max_le_iff]
    exact ⟨by rw [Complex.dist_of_re_eq (by simp)]; simpa [Real.dist_eq] using b.le,
      (half_pos pd).le⟩
  exact (add_le_add (bd z a).2.2.le w).trans (by rw [add_halves])

end PlasmaLean.Circular.Construction.Flow.Persist

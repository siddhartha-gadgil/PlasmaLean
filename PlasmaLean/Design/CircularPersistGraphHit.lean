/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistMeet
public import PlasmaLean.Design.CircularPersistCone
public import PlasmaLean.Design.CircularPersistSafe
public import PlasmaLean.Design.CircularPersistReal

/-! # Intersection from an invariant magnetic graph -/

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

theorem graph_hit {T : Plane → Plane} {f : ℝ → ℝ} {r : ℝ} {ρ : Plane → ℝ}
    {Y : ℝ → Plane} {Ω : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (atT : AnalyticOnNhd ℝ T (band f r)) (dt : degree T) (ar : Preserves (band f r) T ρ)
    (inv : ∀ t, (T (t,f t)).2 = f (T (t,f t)).1)
    (cy : ContDiff ℝ 1 Y) (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band f r) (py : ∀ t, 0 < (deriv Y t).1)
    (rot : ∀ t, T (Y t) = Y (t+Ω)) :
    ∃ s δ : ℝ, 0 < s ∧ s ≤ r ∧ 0 < δ ∧ ∀ Z : ℝ → Plane, ContDiff ℝ 2 Z →
      (∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane)) → (∀ t, Z t ∈ band f s) →
      (∀ t, 0 < deriv (fun u => (Z u).1) t) →
      (∀ t, dist (Z t) (Y t) ≤ δ ∧ dist (deriv Z t) (deriv Y t) ≤ δ) →
      ∃ t u, T (Z t) = Z u := by
  obtain ⟨s,ps,le,safe⟩ := safe_band af.continuous pf pr dt
    (fun x hx => (atT x hx).continuousAt.continuousWithinAt) inv
  have pos (t) : 0 < (fderiv ℝ T (Y t) (deriv Y t)).1 := by
    have h : T ∘ Y = fun u => Y (u+Ω) := funext rot
    have k := ((atT _ (my t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (cy.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [h,deriv_comp_add_const] at k
    rw [← k]
    exact py _
  obtain ⟨δ,pδ,bd⟩ := cone dt dy cy (fun t => atT _ (my t)) pos
  refine ⟨s,δ,ps,le,pδ,?_⟩
  intro Z cz dz mz pz near
  have mem (t) : Z t ∈ band f r := lt_of_lt_of_le (mz t : |(Z t).2 - f (Z t).1| < s) le
  have reg := ar.2.2.2.2.1
  refine meet_of_action af pf (fun x hx => (reg x (Or.inl hx)).1)
    (fun x hx => (reg x (Or.inl hx)).2) ar.1 (cz.of_le (by decide)) ?_ dz ?_ mem
    (fun t => safe (mz t)) pz ?_ (action_preserved af pf atT dt ar inv le safe cz dz mz)
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      (atT _ (mem t)).contDiffAt.comp t ((cz.of_le (by decide)).contDiffAt)
  · intro t
    simp only [dz t,dt (Z t)]
  · intro t
    have e := (atT _ (mem t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (cz.differentiable (by decide) t).hasDerivAt
    have k := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t e
    exact k.deriv.symm ▸ bd t _ _ (near t).1 (near t).2

end Persist

end PlasmaLean.Circular.Construction.Flow

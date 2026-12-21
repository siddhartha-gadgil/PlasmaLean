/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearUniform

/-! # Preparation from a positive reciprocal density and geometric tube estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane}

def LocalData (g : InvariantGraph τ s r E) :=
  ∃ (P : Angles → Angles) (q : Angles → ℂ) (M J R v C a d : ℝ),
    (∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x)) ∧
    (∀ x : Plane, x.2 ∈ Ioo 1 5 → 0 < (q (embedPoint x)).re ∧ (q (embedPoint x)).im = 0) ∧
    1 ≤ M ∧ 0 < v ∧ 0 < C ∧
    0 < a ∧ a ≤ d ∧ d ≤ 1/4 ∧ a ≤ R ∧
    (∀ (Y : ℂ → Angles) (w e : ℝ), 0 < w → w ≤ v → 0 ≤ e →
      Trial P Y q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M w d e →
      Tube P Y q (shift τ s r) w M (divisorScale τ s) J R) ∧
    ∃ᶠ σ : ℝ in 𝓝[>] 0, ∃ X : ℂ → Angles,
      (∀ z : ℂ, |z.im| < 7*σ → DifferentiableAt ℂ X z) ∧
      (∀ t : ℝ, RealPair (X t)) ∧ Periods P X q ∧
      (∀ z : ℂ, |z.im| < 7*σ → ‖X z - embedPoint (g.H z.re,r+g.V z.re)‖ ≤ d-a) ∧
      (∀ z : ℂ, |z.im| < 7*σ →
        ‖deriv X z - embedPoint (deriv g.H z.re,deriv (fun t => r+g.V t) z.re)‖ ≤ d-a) ∧
      ∀ z : ℂ, |z.im| < 7*σ → ‖residual P X (shift τ s r) z‖ ≤ C*σ^9

theorem LocalData.prepared {g : InvariantGraph τ s r E} (h : LocalData g)
    (input : CircleInput τ s r E) : Prepared g := by
  obtain ⟨P,q,M,J,R,v,C,a,d,agree,pos,hm,pv,pc,pa,pad,margin,rad,unif,approx⟩ := h
  obtain ⟨N,ref⟩ := reference_exists g input
  obtain ⟨K,bounds⟩ := uniform_shear g input agree pos hm
  exact ⟨P,q,M,K,J,R,N,v,C,a,d,agree,ref P agree,hm,pv,pc,pa,pad,margin,rad,
    fun Y w e pw le pe x => bounds Y _ w d e J R pw margin x (unif Y w e pw le pe x),approx⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeExists

/-! # The sole approximation input for the analytic circle iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

def Approximation {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)
    (P : Angles → Angles) (δ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ σ : ℝ in 𝓝[>] 0, ∃ X : ℂ → Angles,
      (∀ z : ℂ, |z.im| < 7*σ → DifferentiableAt ℂ X z) ∧
      (∀ t : ℝ, RealPair (X t)) ∧ (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) ∧
      (∀ z : ℂ, |z.im| < 7*σ → ‖X z - embedPoint (g.H z.re,r+g.V z.re)‖ ≤ δ) ∧
      (∀ z : ℂ, |z.im| < 7*σ →
        ‖deriv X z - embedPoint (deriv g.H z.re,deriv (fun t => r+g.V t) z.re)‖ ≤ δ) ∧
      ∀ z : ℂ, |z.im| < 7*σ → ‖residual P X (shift τ s r) z‖ ≤ C*σ^9


theorem Extension.threshold (h : Extension g P q) (input : CircleInput τ s r E) :
    ∃ δ : ℝ, 0 < δ ∧ (Approximation g P δ → AnalyticCircle τ s r E) := by
  obtain ⟨M,J,d,hm,pd,md,unif⟩ := h.bounds input
  refine ⟨d-d/2,by linarith,?_⟩
  rintro ⟨C,pc,approx⟩
  have data : LocalData g := by
    refine ⟨P,q,M,J,d,1,C,d/2,d,h.agree,h.pos,hm,one_pos,pc,by linarith,by linarith,
      md,by linarith,fun Y w e _ _ _ => unif Y w e,?_⟩
    apply approx.mono
    rintro σ ⟨X,hol,re,per,close,slope,small⟩
    exact ⟨X,hol,re,⟨per,h.ret,h.den⟩,close,slope,small⟩
  exact (data.prepared input).circle input

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

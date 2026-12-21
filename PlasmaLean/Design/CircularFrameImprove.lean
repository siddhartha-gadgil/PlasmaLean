/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameClose

/-! # A complete quadratic step near a real reference graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}

structure Reference (P : Angles → Angles) (H I : ℝ → ℝ) (N : ℝ) : Prop where
  bounded : 0 ≤ N
  inside : ∀ t, I t ∈ Icc (3/2:ℝ) (9/2)
  low : ∀ t, 1/2 ≤ deriv H t
  high : ∀ t, |deriv I t| ≤ N
  agreement : ∃ Q : Plane → Plane, MeetsGraphs 1 5 Q ∧
    ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (Q x)

variable {H I : ℝ → ℝ} {N d : ℝ}

theorem Reference.trace {Y : ℂ → Angles} (ref : Reference P H I N)
    (hol : ∀ t : ℝ, DifferentiableAt ℂ Y t) (real : ∀ t : ℝ, RealPair (Y t))
    (per : Periods P Y q) (near : CloseGraph Y H I d) (small : d ≤ 1/4) (Ω : ℝ) :
    GraphTrace P Y Ω (4*N+1) := by
  obtain ⟨Q,hit,agree⟩ := ref.agreement
  exact near_trace hit Ω H I ref.inside ref.bounded ref.low ref.high hol
    (fun t => (real t).embed) (fun t => per.curve t)
    (fun t => (near.1 t).trans small) (fun t => (near.2 t).trans small) agree

def nextCost (M K N J : ℝ) := 2*M^4 * nonlinearCost M K (4*N+1) J

def nextError (M K N J e σ : ℝ) := nextCost M K N J * e^2 / σ^8

theorem StepData.improve {τ s r : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : StepData P X q (shift τ s r) b M K (divisorScale τ s) e J R)
    (real : Reality P X q) (ref : Reference P H I N) (near : CloseGraph X H I d)
    (pe : 0 ≤ e) (p : 0 < σ) (u : σ ≤ 1) (lt : 3*σ < b)
    (fits : stepRadius M K e σ ≤ R) (small : d + stepRadius M K e σ / σ ≤ 1/4) :
    ∃ Y, Correction P X Y q (shift τ s r) b σ M K (divisorScale τ s) e J (4*N+1) ∧
      CloseGraph Y H I (d + stepRadius M K e σ / σ) ∧
      ∀ z : ℂ, |z.im| < b-3*σ →
        ‖residual P Y (shift τ s r) z‖ ≤ divisorScale τ s * nextError M K N J e σ / (2*M^4) := by
  obtain ⟨Y,step⟩ := h.advance hf ht hs real pe (show 0 ≤ 4*N+1 by linarith [ref.bounded])
    p u (by linarith) fits
  have close := step.close h.hol p u lt near
  have tr := ref.trace (fun t => step.hol t (by simp; linarith)) step.real step.periods
    close small (shift τ s r)
  refine ⟨Y,step,close,?_⟩
  intro z hz
  refine (step.defect tr z (by linarith)).trans_eq ?_
  have pm := zero_lt_one.trans_le h.one
  unfold nextError nextCost
  field_simp

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

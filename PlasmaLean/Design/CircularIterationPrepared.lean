/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationConverge
public import PlasmaLean.Design.CircularIterationStartup

/-! # Sufficient approximation and neighbourhood estimates for an analytic invariant circle -/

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

def Prepared (g : InvariantGraph τ s r E) :=
  ∃ (P : Angles → Angles) (q : Angles → ℂ) (M K J R N v C a d : ℝ),
    (∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x)) ∧
    Reference P g.H (fun t => r+g.V t) N ∧ 1 ≤ M ∧ 0 < v ∧ 0 < C ∧
    0 < a ∧ a ≤ d ∧ d ≤ 1/4 ∧ a ≤ R ∧
    (∀ (Y : ℂ → Angles) (w e : ℝ), 0 < w → w ≤ v → 0 ≤ e →
      Trial P Y q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M w d e →
      StepData P Y q (shift τ s r) w M K (divisorScale τ s) e J R ∧ Reality P Y q) ∧
    ∃ᶠ σ : ℝ in 𝓝[>] 0, ∃ X : ℂ → Angles,
      (∀ z : ℂ, |z.im| < 7*σ → DifferentiableAt ℂ X z) ∧
      (∀ t : ℝ, RealPair (X t)) ∧ Periods P X q ∧
      (∀ z : ℂ, |z.im| < 7*σ → ‖X z - embedPoint (g.H z.re,r+g.V z.re)‖ ≤ d-a) ∧
      (∀ z : ℂ, |z.im| < 7*σ →
        ‖deriv X z - embedPoint (deriv g.H z.re,deriv (fun t => r+g.V t) z.re)‖ ≤ d-a) ∧
      ∀ z : ℂ, |z.im| < 7*σ → ‖residual P X (shift τ s r) z‖ ≤ C*σ^9

theorem Prepared.circle {g : InvariantGraph τ s r E} (h : Prepared g)
    (input : CircleInput τ s r E) : AnalyticCircle τ s r E := by
  obtain ⟨P,q,M,K,J,R,N,v,C,a,d,agree,ref,hm,pv,pc,pa,pad,margin,rad,unif,approx⟩ := h
  have ht := input.1
  have hs := input.2.1
  have pg : 0 < divisorScale τ s := by unfold divisorScale; positivity
  have ev := startup (K := K) (N := N) (J := J) pg hm pa pc
  have lim : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ ∧ σ ≤ 1 ∧ 7*σ ≤ v := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < min 1 (v/7) by positivity))] with σ p u
    obtain ⟨l,m⟩ := lt_min_iff.mp (show σ < min 1 (v/7) from u)
    exact ⟨p,l.le,by linarith⟩
  obtain ⟨σ,⟨X,hol,re,per,close,slope,bd⟩,⟨e,pe,err,mv,small⟩,ps,u,le⟩ :=
    (approx.and_eventually (ev.and lim)).exists
  have scheme : Scheme P q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s)
      M K J R N σ σ e a d :=
    ⟨ref,ps,ps,u,pe,pa,pad,margin,rad,err,mv,fun Y w E lo hi =>
      unif Y w E (ps.trans_le lo) (by linarith)⟩
  apply scheme.converge g input agree (X := X)
  rw [show σ+6*σ = 7*σ by ring]
  exact ⟨hol,re,per,close,slope,fun z hz => (bd z hz).trans small⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

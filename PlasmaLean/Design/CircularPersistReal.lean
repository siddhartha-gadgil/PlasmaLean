/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # Real traces and derivatives of complex trial curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

def traceReal (X : ℂ → Angles) (t : ℝ) : Plane := ((X t).1.re,(X t).2.re)

theorem trace_regular {X : ℂ → Angles} (ax : ∀ t : ℝ, DifferentiableAt ℂ X t)
    (an : ∀ t : ℝ, AnalyticAt ℂ X t) (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) :
    ContDiff ℝ 2 (traceReal X) ∧
    (∀ t, traceReal X (t+2*π) = traceReal X t + ((2*π,0):Plane)) ∧
    ∀ t : ℝ, deriv (traceReal X) t = ((deriv X t).1.re,(deriv X t).2.re) := by
  refine ⟨?_,?_,?_⟩
  · have sm : AnalyticOnNhd ℝ (traceReal X) univ := by
      intro t _
      have a : AnalyticAt ℝ (fun u : ℝ => X u) t :=
        ((an t).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
      exact ((Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp a)).prod
        ((Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp a))
    exact sm.contDiff
  · intro t
    simp [traceReal,per,Prod.mk_add_mk]
  · intro t
    have u : HasDerivAt (fun z => (X z).1) (deriv X t).1 (t:ℂ) := (ax t).hasDerivAt.fst
    have v : HasDerivAt (fun z => (X z).2) (deriv X t).2 (t:ℂ) := (ax t).hasDerivAt.snd
    exact (u.real_of_complex.prodMk v.real_of_complex).deriv

theorem trace_close {X : ℂ → Angles} {H I : ℝ → ℝ} {δ : ℝ}
    (an : ∀ t : ℝ, AnalyticAt ℂ X t) (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (h : CloseGraph X H I δ) : ∀ t, dist (traceReal X t) (H t,I t) ≤ δ ∧
      dist (deriv (traceReal X) t) (deriv H t,deriv I t) ≤ δ := by
  have bound {z : Angles} {p : Plane} (b : ‖z - embedPoint p‖ ≤ δ) :
      dist (z.1.re,z.2.re) p ≤ δ := by
    rw [Prod.dist_eq,max_le_iff]
    simpa [Real.dist_eq,embedPoint] using And.intro
      ((Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans b))
      ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans b))
  intro t
  rw [(trace_regular (fun u => (an u).differentiableAt) an per).2.2 t]
  exact ⟨bound (h.1 t),bound (h.2 t)⟩

end PlasmaLean.Circular.Construction.Flow.Persist

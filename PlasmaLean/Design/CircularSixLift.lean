/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixDisjoint

/-! # Real analytic lifts of the nearby invariant curves -/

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

open RotationSeries

def LiftCurve (T : Plane → Plane) (H I : ℝ → ℝ) (ω a : ℝ) (Z : ℝ → Plane) :=
  AnalyticOnNhd ℝ Z univ ∧ (∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane)) ∧
  (∀ t, 1/8 ≤ deriv (fun u => (Z u).1) t) ∧
  (∀ t, T (Z t) = Z (t+ω)) ∧
  ∀ t, dist (Z t) (H t,I t) ≤ a ∧ dist (deriv Z t) (deriv H t,deriv I t) ≤ a

theorem lift_curve {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {H I : ℝ → ℝ} {Ω γ : ℝ}
    (h : Persists S T ρ H I Ω) (pg : 0 < γ)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (ai : AnalyticOnNhd ℝ I univ) (pi : Function.Periodic I (2*π)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ω : ℝ in 𝓝 Ω, ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve T H I ω (D*|ω-Ω|) Z := by
  obtain ⟨P,q,b,D,hp,pb,pd,curves⟩ := h γ pg
  obtain ⟨N,high⟩ := height_bound ai pi
  have f : Continuous (fun ω : ℝ => D*|ω-Ω|) := by fun_prop
  have sm : ∀ᶠ ω : ℝ in 𝓝 Ω, D*|ω-Ω| < 1/8 :=
    f.continuousAt.eventually (gt_mem_nhds (by norm_num))
  refine ⟨D,pd,?_⟩
  filter_upwards [curves,sm] with ω get small
  intro hf
  obtain ⟨X,re,per,close,sol⟩ := get hf
  have diff : DifferentiableOn ℂ X {z : ℂ | |z.im| < b} :=
    fun z hz => (sol z hz).1.differentiableWithinAt
  have an (t : ℝ) : AnalyticAt ℂ X t := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp [pb]))
  have deg := (trace_regular (fun t => (an t).differentiableAt) an per.curve).2.1
  refine ⟨traceReal X,?_,deg,(trace_bounds an per.curve close low high small.le).1,?_,
    trace_close an per.curve close⟩
  · intro t _
    have a : AnalyticAt ℝ (fun u : ℝ => X u) t :=
      ((an t).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
    exact ((Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp a)).prod
      ((Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp a))
  intro t
  have e : embedPoint (T (traceReal X t)) = embedPoint (traceReal X (t+ω)) := by
    rw [← hp.agree,show embedPoint (traceReal X t) = X t from (re t).embed.symm,
      (sol t (by simp [pb])).2,← Complex.ofReal_add]
    exact (re _).embed
  simpa [embedPoint] using congrArg (fun q : Angles => (q.1.re,q.2.re)) e

end Persist

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalExtension

/-! # Real analytic exterior curves with quantitative launch control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

theorem real_accumulation {F : Plane → Plane} {α ζ r : ℝ} (pr : 0 < r)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r)) (df : degree F)
    (ar : Preserves (band (fun _ => 0) r) F (fun _ => 1))
    (eq : ∀ t, F (t,0) = (t+2*π*α,0)) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (τ : ℝ) (pt : 0 < τ) :
    ∃ (β m : ℝ) (Z : ℝ → Plane), Irrational β ∧ (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧ |β-α| < τ ∧ 0 < m ∧
      (∀ t, m ≤ (Z t).2) ∧ LiftCurve F id (fun _ => 0) (2*π*β) τ Z := by
  obtain ⟨P,w,N,J,R,pw,h⟩ := canonical_extension pr af df ar eq
  obtain ⟨l,pl,le,safe⟩ := safe_band continuous_const (fun _ => rfl) pr df
    af.continuousOn (fun t => by rw [eq])
  obtain ⟨b,pb,pick⟩ := h.accumulation pw pz ha af ar pl le safe
  obtain ⟨β,y,m,X,ib,ret,near,_,pm,tr,solution,pos⟩ := pick (min τ (1/8)) (by positivity)
  have low : ∀ t : ℝ, deriv id t ∈ Icc (1/4:ℝ) 3 := by intro t; norm_num
  have high : ∀ t : ℝ, |deriv (fun _ : ℝ => (0:ℝ)) t| ≤ 1 := by simp
  have close : CloseGraph X id (fun _ => 0) (min τ (1/8)) := by
    constructor <;> intro t
    · simpa [embedPoint] using (solution t (by simpa using pb)).2.1.le
    · simpa [embedPoint] using (solution t (by simpa using pb)).2.2.le
  have small := min_le_right τ ((1:ℝ)/8)
  have per := tr.periods
  have re := tr.real
  have diff : DifferentiableOn ℂ X {z : ℂ | |z.im| < b} :=
    fun z hz => (tr.hol z hz).differentiableWithinAt
  have an (t : ℝ) : AnalyticAt ℂ X t := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp [pb]))
  have deg := (trace_regular (fun t => (an t).differentiableAt) an per.curve).2.1
  have cl := trace_close an per.curve close
  have lt := min_le_left τ ((1:ℝ)/8)
  refine ⟨β,m,traceReal X,ib,ret,near.trans_le lt,pm,pos,?_,deg,
    (trace_bounds an per.curve close low high small).1,?_,fun t =>
      ⟨(cl t).1.trans lt,(cl t).2.trans lt⟩⟩
  · intro t _
    have a : AnalyticAt ℝ (fun u : ℝ => X u) t :=
      ((an t).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
    exact ((Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp a)).prod
      ((Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp a))
  intro t
  have e : embedPoint (F (traceReal X t)) = embedPoint (traceReal X (t+(2*π*β))) := by
    rw [← h.agree,show embedPoint (traceReal X t) = X t from (re t).embed.symm,
      (solution t (by simp [pb])).1,← Complex.ofReal_add]
    exact (re _).embed
  simpa [embedPoint] using congrArg (fun q : Angles => (q.1.re,q.2.re)) e



end RotationSeries

end PlasmaLean.Circular.Construction.Flow

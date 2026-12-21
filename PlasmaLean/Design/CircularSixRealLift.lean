/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixUnique

/-! # Real invariant lifts from complex trial curves -/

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

theorem real_lift {T : Plane → Plane} {H I : ℝ → ℝ}
    {P : Angles → Angles} {q : Angles → ℂ} {X : ℂ → Angles} {ω γ M b d a : ℝ}
    (agree : ∀ x, P (embedPoint x) = embedPoint (T x))
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (ai : AnalyticOnNhd ℝ I univ) (pi : Function.Periodic I (2*π))
    (pb : 0 < b) (small : a ≤ 1/8)
    (tr : Trial P X q H I ω γ M b d 0) (close : CloseGraph X H I a)
    (inv : ∀ z : ℂ, |z.im| < b → P (X z) = X (z+ω)) :
    LiftCurve T H I ω a (traceReal X) := by
  obtain ⟨N,high⟩ := height_bound ai pi
  have per := tr.periods
  have re := tr.real
  have diff : DifferentiableOn ℂ X {z : ℂ | |z.im| < b} :=
    fun z hz => (tr.hol z hz).differentiableWithinAt
  have an (t : ℝ) : AnalyticAt ℂ X t := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp [pb]))
  have deg := (trace_regular (fun t => (an t).differentiableAt) an per.curve).2.1
  refine ⟨?_,deg,(trace_bounds an per.curve close low high small).1,?_,
    trace_close an per.curve close⟩
  · intro t _
    have a : AnalyticAt ℝ (fun u : ℝ => X u) t :=
      ((an t).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
    exact ((Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp a)).prod
      ((Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp a))
  intro t
  have e : embedPoint (T (traceReal X t)) = embedPoint (traceReal X (t+ω)) := by
    rw [← agree,show embedPoint (traceReal X t) = X t from (re t).embed.symm,
      inv t (by simp [pb]),← Complex.ofReal_add]
    exact (re _).embed
  simpa [embedPoint] using congrArg (fun q : Angles => (q.1.re,q.2.re)) e

end Persist

end PlasmaLean.Circular.Construction.Flow

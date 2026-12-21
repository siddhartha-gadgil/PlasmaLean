/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardConstruction
public import PlasmaLean.Design.CircularPolarAnalytic
public import PlasmaLean.Design.CircularTranslatedAnalytic

/-! # From a translated analytic circle to a physical comparison section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionWitness

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  (d : SectionWitness F R z ι)

def SolvedCircle : Prop :=
  ∃ (A B τ s r : ℝ) (l : SectionLift F A B τ s d.Z),
    GoodFrequency τ s r ∧ d.Ω = shift τ s r ∧
    d.chart.lo = 1 ∧ d.chart.hi = 5 ∧ d.chart.R = twistStep τ s l.E ∧
    d.chart.C = (fun q => l.e.symm (s • polarPoint A B q)) ∧ AnalyticCircle τ s r l.E

theorem competitor_of_circle (h : d.SolvedCircle) : d.Competitor := by
  obtain ⟨A,B,τ,s,r,l,hf,om,lo,hi,step,coord,sol⟩ := h
  obtain ⟨X,I,an,mono,deg,per,bnd,inv⟩ := sol.invariant hf l.meets
  let Y := fun t => d.chart.C (X t,I t)
  have inside (t) : I t ∈ Icc d.chart.lo d.chart.hi := by rw [lo,hi]; exact bnd t
  have cont : Continuous (fun t => (X t,I t)) := continuous_iff_continuousAt.mpr
    fun t => (an t trivial).continuousAt
  refine ⟨Y,?_,?_,?_,⟨X,I,cont.fst,cont.snd,deg,inside,fun _ => rfl⟩,mono⟩
  · intro t _
    unfold Y
    rw [coord]
    have ap := (polar_analytic A B (X t,I t) (zero_lt_one.trans_le (bnd t).1)).comp
      (f := fun t => (X t,I t)) (an t trivial)
    exact (l.inverse (X t,I t) (bnd t)).comp
      (f := fun t => s • polarPoint A B (X t,I t)) ((show AnalyticAt ℝ (fun _ : ℝ => s) t from analyticAt_const).smul ap)
  · intro t
    unfold Y
    rw [deg,per t,coord]
    exact congrArg (fun v : Plane => l.e.symm (s • v)) (polar_period A B (X t,I t))
  · intro t
    unfold Y
    rw [d.chart.action _ _ (inside t),step,inv t,← om]

end SectionWitness

end PlasmaLean.Circular.Construction.Flow

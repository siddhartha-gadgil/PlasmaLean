/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationGraph
public import PlasmaLean.Design.CircularIterationLimit


/-! # Passage to the limit in the graph equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

open Filter Topology

theorem circle_of_sequence {τ s r b : ℝ} {E : Plane → Plane} {X : ℕ → ℂ → Angles}
    {u : ℕ → ℝ} (g : InvariantGraph τ s r E) (h : CircleInput τ s r E)
    (pb : 0 < b) (su : Summable u)
    (hol : ∀ n, ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (X n) z)
    (steps : ∀ n, ∀ z : ℂ, |z.im| < b → ‖X (n+1) z - X n z‖ ≤ u n)
    (near : ∀ n, CloseGraph (X n) g.H (fun t => r + g.V t) (1/4))
    (re : ∀ n, ∀ t : ℝ, RealPair (X n t))
    (per : ∀ n, ∀ t : ℝ, X n (t+2*π) = X n t + ((2*π,0) : Angles))
    (defect : ∀ t : ℝ, Tendsto (fun n =>
      embedPoint (twistStep τ s E ((X n t).1.re,(X n t).2.re)) -
        X n (t + (shift τ s r : ℂ))) atTop (𝓝 0)) : AnalyticCircle τ s r E := by
  obtain ⟨Y,lim⟩ := strip_limit su hol steps
  have l (t : ℝ) := (lim t (by simp [pb])).2
  have cy : CloseGraph Y g.H (fun t => r+g.V t) (1/4) := by
    constructor
    · intro t
      exact le_of_tendsto ((l t).1.sub_const _).norm (Eventually.of_forall fun n => (near n).1 t)
    · intro t
      exact le_of_tendsto ((l t).2.sub_const _).norm (Eventually.of_forall fun n => (near n).2 t)
  refine analytic_circle_of_limit (fun t => (g.slope t).1)
    (fun t => by simpa using g.bounds.2.2 t) cy ?_ ?_ ?_ ?_
  · have df : DifferentiableOn ℂ Y {z : ℂ | |z.im| < b} :=
      fun z hz => (lim z hz).1.differentiableWithinAt
    exact fun t => df.analyticAt ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds
      (by simp [pb]))
  · intro t
    have r₁ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp (l t).1)
    have r₂ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp (l t).1)
    exact ⟨tendsto_nhds_unique r₁ (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (re n t).1.symm)),
      tendsto_nhds_unique r₂ (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (re n t).2.symm))⟩
  · intro t
    exact tendsto_nhds_unique (lim (t+2*π) (by simp [pb])).2.1
      (((l t).1.add_const _).congr' (Eventually.of_forall fun n => (per n t).symm))
  · intro t
    let y : Plane := ((Y t).1.re,(Y t).2.re)
    have bnd := (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans (cy.1 t))
    simp only [Prod.snd_sub,embedPoint,Complex.ofReal_re,Complex.sub_re] at bnd
    have act : r + g.V t ∈ Icc (3/2:ℝ) (9/2) := g.action h.2.2.1 t
    have inside : y.2 ∈ Ioo (1:ℝ) 5 := by
      change (Y t).2.re ∈ _
      constructor <;> linarith [act.1,act.2,(abs_le.mp bnd).1,(abs_le.mp bnd).2]
    have ce := (h.2.2.2.2.2.1 y ⟨trivial,inside⟩).continuousAt
    have c : ContinuousAt (twistStep τ s E) y := by unfold twistStep; fun_prop
    have rp : Continuous (fun z : Angles => (z.1.re,z.2.re)) := by fun_prop
    have ep : Continuous embedPoint := by unfold embedPoint; fun_prop
    have lt := ep.continuousAt.tendsto.comp (c.tendsto.comp ((rp.tendsto _).comp (l t).1))
    have right := (lim (t+(shift τ s r : ℂ)) (by simp [pb])).2.1
    exact sub_eq_zero.mp (tendsto_nhds_unique (lt.sub right) (defect t))

end PlasmaLean.Circular.Construction.Flow.RotationSeries

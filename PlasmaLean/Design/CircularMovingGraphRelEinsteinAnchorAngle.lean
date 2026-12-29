/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorMatch

/-! # Stability of the physical winding and separation under label correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {χ X ψ : Label} {x f E : ℝ}

/-- Interval and mismatch checks only on the chosen chart. The tolerance
`E` bounds the derivative error of the inverse Newton label. -/
structure Margin (ψ : Label) (x f E : ℝ) : Prop where
  regular : AnalyticOnNhd ℝ ψ univ
  pos : 0 ≤ E
  small : E < 1
  jac : ∀ z, fderiv ℝ ψ z (1,0) ∈ Icc ((1+E)/2) (2*(1-E))
  gap : ∀ z, E*‖((f,1) : Plane)‖ < |fderiv ℝ ψ z (x,1) - f|

def Corrected (χ : Label) (E : ℝ) :=
  ∃ X : Label, AnalyticOnNhd ℝ X univ ∧ X ∘ relabel χ = Prod.fst ∧
    ∀ z v : Plane, |fderiv ℝ X z v - v.1| ≤ E*‖v‖

theorem Margin.positive (m : Margin ψ x f E) (z : Plane) :
    0 < fderiv ℝ ψ z (1,0) := by
  linarith only [m.pos,(m.jac z).1]

theorem Margin.transfer (m : Margin ψ x f E) (a : AnalyticOnNhd ℝ χ univ)
    (c : Corrected χ E) :
    (∀ z, fderiv ℝ (χ ∘ relabel ψ) z (1,0) ∈ Icc (1/2) 2) ∧
    ∀ z, fderiv ℝ (χ ∘ relabel ψ) z (x,1) ≠ f := by
  obtain ⟨X,ax,inv,bd⟩ := c
  let L := χ ∘ relabel ψ
  have eq : X ∘ relabel L = ψ := by
    funext z
    exact congrFun inv (relabel ψ z)
  have diff (z v : Plane) :
      |fderiv ℝ ψ z v - fderiv ℝ L z v| ≤ E*‖(fderiv ℝ L z v,v.2)‖ := by
    have h : AnalyticAt ℝ L z :=
      (a _ trivial).comp ((m.regular z trivial).prod analyticAt_snd)
    have d : HasFDerivAt (relabel L)
        ((fderiv ℝ L z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      h.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
    rw [← eq,fderiv_comp z (ax _ trivial).differentiableAt d.differentiableAt,d.fderiv]
    exact bd _ _
  constructor
  · intro z
    have lb := m.positive z
    have lo := (m.jac z).1
    have hi := (m.jac z).2
    have bound := diff z (1,0)
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_eq_left (abs_nonneg (_:ℝ))] at bound
    let u := fderiv ℝ L z (1,0)
    change |fderiv ℝ ψ z (1,0) - u| ≤ E*|u| at bound
    change u ∈ Icc (1/2) 2
    have pu : 0 < u := by
      by_contra! bad
      rw [abs_of_nonpos bad,abs_le] at bound
      nlinarith only [bound.2,lb,m.small,bad]
    rw [abs_of_pos pu,abs_le] at bound
    constructor
    · apply le_of_mul_le_mul_left _ (by linarith only [m.pos] : 0 < 1+E)
      linarith only [bound.2,lo]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr m.small)
    linarith only [bound.1,hi]
  intro z hz
  have h := diff z (x,1)
  change fderiv ℝ L z (x,1) = f at hz
  rw [hz] at h
  exact (m.gap z).not_ge h


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

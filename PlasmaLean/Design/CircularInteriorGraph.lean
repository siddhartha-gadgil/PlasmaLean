/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPositiveSlope

/-! # An interior invariant graph with a quantitative angular derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {τ s r : ℝ} {E : Plane → Plane}

structure InvariantGraph (τ s r : ℝ) (E : Plane → Plane) where
  H : ℝ ≃ₜ ℝ
  V : ℝ → ℝ
  bounds : GraphBounds H V
  degree : ∀ t, H (t+2*π) = H t+2*π
  periodic : Function.Periodic V (2*π)
  equation : ∀ t, twistStep τ s E (H t,r+V t) = (H (t+shift τ s r),r+V (t+shift τ s r))

theorem CircleInput.graph (h : CircleInput τ s r E) : Nonempty (InvariantGraph τ s r E) := by
  obtain ⟨_,_,hf,_,hit,_,sol⟩ := h
  obtain ⟨H,V,_,b,_,deg,per,_,_,_,_,rot⟩ := sol.rotation hf hit
  exact ⟨⟨H,V,b,deg,per,rot⟩⟩

namespace InvariantGraph
variable (g : InvariantGraph τ s r E)

def X (t : ℝ) : Plane := (g.H t,r+g.V t)

theorem smooth : ContDiff ℝ 17 g.X :=
  g.bounds.1.1.prodMk (contDiff_const.add g.bounds.1.2)

theorem slope (t : ℝ) : deriv g.H t ∈ Icc (1/2:ℝ) (3/2) :=
  slope_bounds g.bounds.1.1 g.bounds.2.1 t

theorem action (hf : GoodFrequency τ s r) (t : ℝ) : (g.X t).2 ∈ Icc (3/2:ℝ) (9/2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (g.bounds.2.2 t)
  change r + g.V t ∈ Icc (3/2:ℝ) (9/2)
  constructor <;> linarith [hf.1.1,hf.1.2]

theorem interior (hf : GoodFrequency τ s r) (t : ℝ) : (g.X t).2 ∈ Ioo (1:ℝ) 5 := by
  obtain ⟨a,b⟩ := g.action hf t
  constructor <;> linarith

theorem analytic_circle (a : AnalyticOnNhd ℝ g.X univ) : AnalyticCircle τ s r E := by
  refine ⟨g.H,g.V,0,positive_lift g.bounds.1.1 g.bounds.2.1,a,
    g.bounds.1.2.continuous,g.degree,g.periodic,fun t => (g.bounds.2.2 t).trans (by norm_num),?_⟩
  intro t
  obtain ⟨x,y⟩ := Prod.mk.inj (g.equation t)
  simp only [shift] at x y ⊢
  constructor <;> linarith

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow

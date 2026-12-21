/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitHol

/-! # Joint regularity of the lifted metric residuals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace ComplexMetric
open JetData Setup

variable {f : ComplexMetric} {t : ℂ} {z : Angles} {v : State5}
    (h : f.Good t z (position v)) (j : v.2.2.1 ≠ 0)

include h j

theorem Good.joint :
    DifferentiableAt ℂ (fun p : Point => f.H p.1 p.2.1 (position p.2.2)) (t,z,v) ∧
    DifferentiableAt ℂ (fun p : Point => f.V p.1 p.2.1 (position p.2.2)) (t,z,v) ∧
    DifferentiableAt ℂ (fun p : Point => f.curvature p.1 p.2.1 p.2.2) (t,z,v) := by
  have dw : DifferentiableAt ℂ (fun p : Point => position p.2.2) (t,z,v) := by
    unfold position Setup.momentum
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact j)
  obtain ⟨a,b,c⟩ := Good.along (T := Prod.fst) (Z := fun p : Point => p.2.1)
    (x := (t,z,v)) h (by fun_prop) (by fun_prop) dw
  refine ⟨a,b,?_⟩
  simp only [curvature,div_eq_mul_inv]
  exact c.mul ((show DifferentiableAt ℂ (fun p : Point => p.2.2.2.2.1^2) (t,z,v) by
    fun_prop).inv (pow_ne_zero _ j))

theorem Good.errors (ω : ℂ) :
    DifferentiableAt ℂ (fun p : Point => energy (f.H p.1 p.2.1) p.2.2) (t,z,v) ∧
    DifferentiableAt ℂ (fun p : Point => winding ω (f.V p.1 p.2.1) p.2.2) (t,z,v) := by
  obtain ⟨a,b,_⟩ := h.joint j
  refine ⟨DifferentiableAt.add ?_ a,b.sub ?_⟩
  · simp only [div_eq_mul_inv]
    fun_prop (disch := exact j)
  · fun_prop

theorem Good.residual (ω : ℂ) :
    DifferentiableAt ℂ (energy (f.H t z)) v ∧ DifferentiableAt ℂ (winding ω (f.V t z)) v := by
  have d : DifferentiableAt ℂ (fun y : State5 => (t,z,y)) v := by fun_prop
  obtain ⟨a,b⟩ := h.errors j ω
  exact ⟨a.comp (f := fun y : State5 => (t,z,y)) v d,
    b.comp (f := fun y : State5 => (t,z,y)) v d⟩

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltGraph
public import PlasmaLean.Design.CircularTiltCritical

/-! # Testing with two straightening coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace TiltGraph
variable {H V : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

def remainder (z : ℝ × ℝ) :=
  H z (Y.mom z) - H z (X.mom z) - V z (X.mom z)*(Y.mom z-X.mom z)

theorem test (s : ℝ) :
    ∃ z, Y.mom z - X.mom z = (e-b)*X.jac z + s*(Y.jac z-X.jac z) ∧
      -remainder X Y z = (e-b)*ω + (Y.c-X.c) +
        s*(η-ω - Y.jac z*(V z (Y.mom z)-V z (X.mom z))) := by
  let G := (Y.F-X.F) - s • (Y.A-X.A)
  have cg : ContDiff ℝ 1 G := (Y.cf.sub X.cf).sub ((Y.ca.sub X.ca).const_smul s)
  have fa (x y) : G (x+2*π,y) = G (x,y)+2*π*(e-b) := by
    simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Y.fa,X.fa,Y.pa,X.pa]
    ring
  have fu (x y) : G (x,y+2*π) = G (x,y)+2*π*(Y.c-X.c) := by
    simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Y.fu,X.fu,Y.pu,X.pu]
    ring
  obtain ⟨z,h⟩ := tilt_critical cg X.ca fa fu X.pa X.pu
  have D := (((Y.cf.differentiable one_ne_zero z).hasFDerivAt.sub
    (X.cf.differentiable one_ne_zero z).hasFDerivAt).sub
    (((Y.ca.differentiable one_ne_zero z).hasFDerivAt.sub
    (X.ca.differentiable one_ne_zero z).hasFDerivAt).const_smul s)).fderiv
  unfold G at h
  rw [D] at h
  simp only [sub_apply,smul_apply,smul_eq_mul] at h
  have a := h (1,0)
  have u := h (0,1)
  rw [X.hj,Y.hj] at u
  refine ⟨z,?_,?_⟩
  · unfold mom jac
    linarith
  · have v := congrArg (fun v : ℝ => V z (X.mom z)*v) a
    unfold mom at v
    unfold remainder mom jac
    linarith [congrArg (fun v : ℝ => s*v) (Y.flow z),
      congrArg (fun v : ℝ => (e-b-s)*v) (X.flow z)]

end TiltGraph

end PlasmaLean.Circular.CoilControl

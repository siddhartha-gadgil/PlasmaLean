/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAutonomousJoint
public import PlasmaLean.Design.CircularFlowDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Joint differentiability for complete autonomous flows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {φ : ℝ → E → E}

/-- Promote the time parameter to a constant component of a larger state.
The time-one map of the enlarged flow samples all original times, including
negative times, so one variational equation suffices. -/
theorem joint_differentiable (hf : ContDiff ℝ 1 f) (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t) :
    Differentiable ℝ (Function.uncurry φ) := by
  let F : ℝ × E → ℝ × E := fun p => (0,p.1 • f p.2)
  let ψ : ℝ → ℝ × E → ℝ × E := fun s p => (p.1,φ (s*p.1) p.2)
  have c : ContDiff ℝ 1 F := contDiff_const.prodMk (contDiff_fst.smul (hf.comp contDiff_snd))
  have z : ∀ p, ψ 0 p = p := by intro p; simp [ψ,start]
  have a (p : ℝ × E) (s : ℝ) : HasDerivAt (fun u => ψ u p) (F (ψ s p)) s := by
    have b : HasDerivAt (fun u => u * p.1) p.1 s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const p.1
    have db := (ode p.2 (s*p.1)).scomp s b
    exact (hasDerivAt_const s p.1).prodMk db
  have d : Differentiable ℝ (ψ 1) := by
    intro x
    obtain ⟨_,_,dx,_⟩ := FlowVariation.autonomous c (JointFlow.joint c z a) z a x zero_le_one
    exact dx.differentiableAt
  have e := d.snd
  simp only [ψ,one_mul] at e
  exact e

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

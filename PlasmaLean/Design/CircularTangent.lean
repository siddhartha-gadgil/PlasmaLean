/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStepBounds

/-! # Periodic tangent and phase normalization of moving-frame corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}


theorem Stage.tangent (st : Stage τ s r δ E k Y c) :
    let W := deriv (embed r Y)
    (∀ t, HasDerivAt (embed r Y) (W t) t) ∧ ContDiff ℝ 299 W ∧
      Function.Periodic W (2*π) := by
  have cf : ContDiff ℝ 300 (embed r Y) := st.embed_smooth 300
  refine ⟨fun t => (cf.differentiable (by norm_num) t).hasDerivAt,cf.deriv' ,?_⟩
  intro t
  have e : (fun x => embed r Y (x+2*π)) = fun x => embed r Y x + (2*π,0) := by
    funext x
    ext <;> simp [embed,st.period x]
    ring
  have hf := cf.differentiable (by norm_num)
  have d := (hf (t+2*π)).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const (2*π))
  change HasDerivAt (fun x => embed r Y (x+2*π)) _ t at d
  rw [e,one_smul] at d
  exact d.unique ((hf t).hasDerivAt.add_const _)

variable {W X : ℝ → Plane} {ξ h : ℝ → ℝ} {b Ω : ℝ}

/-- The free additive constant in the angular correction is fixed at t=0. -/
theorem FrameStep.normalize (a : FrameStep τ s Ω c E X W ξ h b) :
    FrameStep τ s Ω c E X W (fun t => ξ t - ξ 0) h b := by
  refine ⟨a.regular,?_,a.vertical⟩
  intro t
  rw [sub_sub_sub_cancel_right]
  exact a.angle t

end CircleEquation
end PlasmaLean.Circular.Construction.Flow

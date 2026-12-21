/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationScaled

/-! # Controlling the omitted normal mean via intersection of graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Real

variable {P : Plane → Plane} (hit : MeetsGraphs 1 5 P) (H : ℝ ≃ₜ ℝ) (I : ℝ → ℝ)
    (ci : Continuous I) (deg : ∀ t, H (t+2*π) = H t+2*π) (per : Function.Periodic I (2*π))
    (hi : ∀ t, I t ∈ Icc 1 5)
include hit ci deg per hi

theorem graph_hit : ∃ t u : ℝ, P (H t,I t) = (H u,I u) := by
  have inv : ∀ x, H.symm (x + 2*π) = H.symm x + 2*π := by
    intro x
    apply H.injective
    rw [deg,H.apply_symm_apply,H.apply_symm_apply]
  have period : Function.Periodic (I ∘ H.symm) (2*π) := by
    intro x
    simp only [Function.comp_apply,inv,per _]
  obtain ⟨x,hx⟩ := hit _ (ci.comp H.symm.continuous) period (fun x => hi _)
  refine ⟨H.symm x,H.symm (P (x,I (H.symm x))).1,?_⟩
  rw [H.apply_symm_apply,H.apply_symm_apply]
  exact Prod.ext rfl hx

theorem normal_bound (Ω m L ε : ℝ) (p : 0 ≤ L)
    (lip : ∀ x y, |I x - I y| ≤ L * |H x - H y|) (d : ℝ → ℝ)
    (xerr : ∀ t, |(P (H t,I t)).1 - H (t+Ω)| ≤ ε)
    (yerr : ∀ t, |(P (H t,I t)).2 - I (t+Ω) - m*d t| ≤ ε) :
    ∃ t, |m*d t| ≤ (1+L)*ε := by
  obtain ⟨t,u,hu⟩ := graph_hit hit H I ci deg per hi
  specialize xerr t
  specialize yerr t
  rw [hu] at xerr yerr
  have bd := (lip u (t+Ω)).trans (mul_le_mul_of_nonneg_left xerr p)
  refine ⟨t,?_⟩
  change |I u - I (t+Ω) - m*d t| ≤ ε at yerr
  rw [abs_le] at bd yerr ⊢
  constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow.RotationSeries

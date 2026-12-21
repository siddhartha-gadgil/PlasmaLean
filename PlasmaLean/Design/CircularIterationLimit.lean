/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameReference
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic limit and convergence of the moving tangents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton Filter Topology

theorem strip_limit {X : ℕ → ℂ → Angles} {b : ℝ} {u : ℕ → ℝ}
    (hs : Summable u) (hol : ∀ n, ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (X n) z)
    (steps : ∀ n, ∀ z : ℂ, |z.im| < b → ‖X (n+1) z - X n z‖ ≤ u n) :
    ∃ Y : ℂ → Angles, ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z ∧
      Tendsto (fun n => X n z) atTop (𝓝 (Y z)) ∧
      Tendsto (fun n => deriv (X n) z) atTop (𝓝 (deriv Y z)) := by
  let S := {z : ℂ | |z.im| < b}
  have op : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  obtain ⟨Y,lim,_⟩ := uniform_steps (f := X) (s := S) hs
    (fun n z hz => by rw [dist_comm,dist_eq_norm]; exact steps n z hz)
  have d : ∀ᶠ n in atTop, DifferentiableOn ℂ (X n) S :=
    Eventually.of_forall fun n z hz => (hol n z hz).differentiableWithinAt
  have loc := lim.tendstoLocallyUniformlyOn
  exact ⟨Y,fun z hz => ⟨(loc.differentiableOn d op).differentiableAt (op.mem_nhds hz),
    loc.tendsto_at hz,(loc.deriv d op).tendsto_at hz⟩⟩

end PlasmaLean.Circular.Construction.Flow.RotationSeries

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareExistence

/-! # Holomorphic limits from summable angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Filter Topology

theorem strip_limit {s : ℝ} {f : ℕ → Angular} {u : ℕ → ℝ}
    (su : Summable u) (hol : ∀ n, ∀ z ∈ strip s, DifferentiableAt ℂ (f n) z)
    (values : ∀ z ∈ strip s, ∃ C : ℝ, ∀ n, dist (f n z) (f (n+1) z) ≤ C*u n)
    (steps : ∀ n, ∀ z ∈ strip s, dist (fderiv ℂ (f n) z) (fderiv ℂ (f (n+1)) z) ≤ u n) :
    ∃ g : Angular, (∀ z ∈ strip s, DifferentiableAt ℂ g z) ∧
      ∀ z ∈ strip s, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
  let g : Angular := fun z => limUnder atTop (fun n => f n z)
  have point (z : Angles) (hz : z ∈ strip s) :
      Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    obtain ⟨C,hC⟩ := values z hz
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable (fun n => C*u n) hC (su.mul_left C))
    simpa only [g,hv.limUnder_eq] using hv
  obtain ⟨D,hd,_⟩ := uniform_steps (f := fun n => fderiv ℂ (f n)) su steps
  refine ⟨g,fun z hz => ?_,point⟩
  exact (hasFDerivAt_of_tendstoUniformlyOn (strip_open s) hd
    (fun n w hw => (hol n w hw).hasFDerivAt) point hz).differentiableAt

end PlasmaLean.Circular.CoilControl.Newton

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStepBounds

/-! # Regularity of the twist column along a lifted circle -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {τ s r δ c ε : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Stage.column_regular (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (sm : SmallError 300 ε 1 5 E) :
    ContDiff ℝ 299 (fun t => twistColumn τ (fderiv ℝ E (embed r Y t))) ∧
    Function.Periodic (fun t => twistColumn τ (fderiv ℝ E (embed r Y t))) (2*π) ∧
    ∀ t, ‖fderiv ℝ E (embed r Y t) up‖ ≤ ε := by
  have h (t : ℝ) := sm.global _ (st.action hd hr t)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro t
    have hD : ContDiffAt ℝ 299 (fderiv ℝ E) (embed r Y t) :=
      (h t).1.fderiv_right (by norm_num)
    have cx : ContDiff ℝ 299 (embed r Y) := by simpa using st.embed_smooth 299
    exact contDiffAt_const.add ((hD.comp t cx.contDiffAt).clm_apply contDiffAt_const)
  · intro t
    have eq : embed r Y (t+2*π) = ((embed r Y t).1+2*π,(embed r Y t).2) := by
      ext <;> simp [embed,st.period t]
      ring
    simp only [eq,periodic_derivative sm.1]
  · intro t
    have hb := (h t).2 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hb
    have h1 : ‖up‖ = 1 := by simp [up,Prod.norm_def]
    simpa only [h1,mul_one] using (fderiv ℝ E (embed r Y t)).le_of_opNorm_le hb.le up

end PlasmaLean.Circular.Construction.Flow.CircleEquation

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledLimit

/-! # Existence and uniqueness of complex inverse labels on a smaller strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology Filter Metric

open scoped NNReal

variable {s ε : ℝ} {X : Angular}

theorem scaled_root (hs : 0 < s) (an : AnalyticOnNhd ℂ X (strip s))
    (bd : ∀ z ∈ strip s, dist (X z) z.1 ≤ ε)
    (der : ∀ z ∈ strip s, ‖fderiv ℂ X z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2)
    (small : ε < s/8) (real : RealTrace X) {z : Angles} (hz : z ∈ strip (s/2)) :
    ∃ a : ℂ, X (a,z.2) = z.1 ∧ dist a z.1 ≤ ε ∧ (a,z.2) ∈ strip s ∧
      (z.1.im = 0 → z.2.im = 0 → a.im = 0) ∧
      ∀ b : ℂ, (b,z.2) ∈ strip s → X (b,z.2) = z.1 → b = a := by
  have pe : 0 ≤ ε := dist_nonneg.trans (bd z (smaller (half_le_self hs.le) hz))
  have sub : closedBall z ε ⊆ strip s := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    have h : z ∈ strip (s-ε) := smaller (by linarith : s/2 ≤ s-ε) hz
    simpa only [add_sub_cancel] using strip_add h hy
  have mem (x : ℂ) (hx : x ∈ closedBall z.1 ε) : (x,z.2) ∈ closedBall z ε := by
    simpa [mem_closedBall,Prod.dist_eq,pe] using hx
  let F := fun x : ℂ => z.1 - (X (x,z.2)-x)
  have maps : MapsTo F (closedBall z.1 ε) (closedBall z.1 ε) := by
    intro x hx
    have b := bd _ (sub (mem x hx))
    simpa [F,mem_closedBall,dist_eq_norm] using b
  have lip (x y : ℂ) (hx : x ∈ closedBall z.1 ε) (hy : y ∈ closedBall z.1 ε) :
      dist (F x) (F y) ≤ 1/2 * dist x y := by
    have e := (convex_closedBall z ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℂ) (f := fun w => X w - w.1)
      (fun w hw => ((an w (sub hw)).differentiableAt.hasFDerivAt.sub
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).hasFDerivWithinAt)
      (fun w hw => der w (sub hw)) (mem y hy) (mem x hx)
    unfold F
    rw [dist_sub_left]
    simpa [dist_eq_norm,Prod.norm_def] using e
  have contraction : ContractingWith (1/2) (maps.restrict F _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using!
      lip x y x.property y.property
  obtain ⟨a,ha,fix,lim,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps contraction (mem_closedBall_self pe) (edist_ne_top _ _)
  have eq : X (a,z.2) = z.1 := by
    change z.1 - (X (a,z.2)-a) = a at fix
    linear_combination -fix
  refine ⟨a,eq,ha,sub (mem a ha),?_,?_⟩
  · intro hr hu
    have re : ∀ n : ℕ, (F^[n] z.1).im = 0 := by
      intro n
      induction n with
      | zero => exact hr
      | succ n ih =>
        have p : (((F^[n] z.1).re:ℂ), (z.2.re:ℂ)) = (F^[n] z.1,z.2) :=
          Prod.ext (Complex.ext rfl ih.symm) (Complex.ext rfl hu.symm)
        have e := real (F^[n] z.1).re z.2.re
        rw [p] at e
        rw [Function.iterate_succ_apply']
        simp only [F,Complex.sub_im,hr,e,ih,sub_zero]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr (fun n => (re n).symm))
  · intro b hb eb
    have mb : b ∈ closedBall z.1 ε := by
      rw [mem_closedBall,dist_comm,← eb]
      exact bd _ hb
    have fb : F b = b := by simp [F,eb]
    have le := lip b a mb ha
    rw [fb,show F a = a from fix] at le
    exact dist_le_zero.mp (by linarith [dist_nonneg (x := b) (y := a)])

end PlasmaLean.Circular.CoilControl.Newton

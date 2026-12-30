/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditChoice

/-! # A periodic function cannot dissipate along a constant flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PlasmaLean.Circular.CoilControl Real Set Filter Topology
namespace ReferenceAudit

variable {l L m M ω η b e : ℝ} {H V : ℝ × ℝ → ℝ → ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

private theorem equal_shift {g : ℝ → ℝ} (h : Continuous g) (p : Function.Periodic g (2*π))
    (a : ℝ) (le : ∀ x : ℝ, g (x+a) ≤ g x) (x : ℝ) : g (x+a) = g x := by
  by_contra ne
  have j := lt_add_of_pos_right x two_pi_pos
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt j
    (h.comp (continuous_id.add (continuous_const (y:=a)))).continuousOn h.continuousOn
    (fun x _ => le x) ⟨x,left_mem_Icc.mpr j.le,(le x).lt_of_ne ne⟩
  change (∫ z in x..x+2*π, g (z+a)) < ∫ z in x..x+2*π, g z at lt
  rw [intervalIntegral.integral_comp_add_right,add_right_comm x (2*π) a,
    p.intervalIntegral_add_eq _ x] at lt
  exact lt_irrefl _ lt

theorem no_dissipation {g : ℝ × ℝ → ℝ} (c : ContDiff ℝ 1 g)
    (pa : ∀ x y, g (x+2*π,y) = g (x,y)) (pu : ∀ x y, g (x,y+2*π) = g (x,y))
    (h : ∀ q, fderiv ℝ g q (ω,1) ≤ 0) (q : ℝ × ℝ) :
    fderiv ℝ g q (ω,1) = 0 := by
  let path (z : ℝ × ℝ) (t : ℝ) := (z.1+t*ω,z.2+t)
  have diff (z : ℝ × ℝ) (t : ℝ) :
      HasDerivAt (g ∘ path z) (fderiv ℝ g (path z t) (ω,1)) t := by
    apply (c.differentiable one_ne_zero (path z t)).hasFDerivAt.comp_hasDerivAt
    have l := ((hasDerivAt_id' t).mul_const ω).const_add z.1
    rw [one_mul] at l
    exact l.prodMk ((hasDerivAt_id' t).const_add z.2)
  have anti (z) : Antitone (g ∘ path z) :=
    antitone_of_hasDerivAt_nonpos (diff z) (fun _ => h _)
  have zero (z) : path z 0 = z := by simp [path]
  have a (x y : ℝ) : g (x+2*π*ω,y+2*π) = g (x,y) := by
    rw [pu]
    apply equal_shift (g:=fun t => g (t,y))
      (c.continuous.comp (continuous_id.prodMk continuous_const)) (fun x => pa x y)
    intro z
    have t := anti (z,y) two_pi_pos.le
    rw [Function.comp_apply,Function.comp_apply,zero] at t
    change g (z+2*π*ω,y+2*π) ≤ g (z,y) at t
    rwa [pu] at t
  have last : g (path q (-(2*π))) = g q := by
    rw [← a (path q (-(2*π))).1 (path q (-(2*π))).2]
    simp [path,neg_mul]
  have m : IsLocalMax (g ∘ path q) 0 := by
    filter_upwards [lt_mem_nhds (neg_neg_of_pos two_pi_pos)] with t k
    have e := anti q (le_of_lt (show -(2*π) < t from k))
    simpa only [Function.comp_apply,zero,last] using e
  simpa only [zero] using m.hasDerivAt_eq_zero (diff q 0)

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

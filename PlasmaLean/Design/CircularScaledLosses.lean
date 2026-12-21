/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDilation

/-! # Signed radiative exchange and the steady power margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat

open Fusion DTPlasma Filter
open scoped Topology


variable {V W r S s U Z N M d : ℝ} {sv : ℝ → ℝ}

theorem scaled_losses
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S) (hs : 1 ≤ s)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : 0.9 ≤ d) (cap : d ≤ 1)
    (n : |U+N| < 0.01*((core V).bremsPower 10*s^2))
    (m : |Z+M-U| < (edge (r^2*W)).bremsPower 0.1*s^2/2) :
    ∃ A B, ScaledSteady sv V W r S s U Z N M d A B := by
  have ps : 0 < s := by linarith
  have psq := sq_pos_of_pos ps
  obtain ⟨pc,pe,e⟩ := scale_pressures V W r ps
  obtain ⟨_,rc,ac,fc⟩ := scale_powers (core V) 10 sv ps
  obtain ⟨posR,rad,al,ah,pl,ph⟩ := power_margins pv lo hi
  obtain ⟨posH,ratio⟩ := radiation (show 0 < r^2*W by positivity) small
  have pd := mul_le_mul_of_nonneg_right dep
    (show 0 ≤ (core V).alphaPower sv 10 by linarith)
  have cd := mul_le_mul_of_nonneg_right cap
    (show 0 ≤ (core V).alphaPower sv 10 by linarith)
  let R := (core V).bremsPower 10*s^2
  let H := (edge (r^2*W)).bremsPower 0.1*s^2
  let A := R+(U+N)-d*((core V).alphaPower sv 10*s^2)
  let B := H+(Z+M-U)
  have a : 0 < A := by
    unfold A R
    linarith only [(abs_lt.mp n).1,mul_lt_mul_of_pos_right ah psq,
      mul_le_mul_of_nonneg_right cd psq.le,mul_pos posR psq]
  have b : 0 < B := by
    unfold B H
    linarith only [(abs_lt.mp m).1,mul_pos posH psq]
  have ab : A+B < 0.2*R := by
    unfold A B H R
    linarith only [(abs_lt.mp n).2,(abs_lt.mp m).2,mul_lt_mul_of_pos_right al psq,
      mul_le_mul_of_nonneg_right pd psq.le,mul_le_mul_of_nonneg_right ratio psq.le,mul_pos posR psq]
  refine ⟨A,B,scale_physical pv ps,pc,?_,a,b,?_,?_,?_,?_,?_,?_⟩
  · rw [pc,pe]; ring
  · rw [rc]; exact ab
  · rw [rc,fc]; linarith only [mul_lt_mul_of_pos_right pl psq]
  · rw [rc,ac]; unfold A R; ring
  · rw [e]; unfold B H; ring
  · rw [rc,ac,e]; unfold A B R H; ring
  intro q hq
  have psS : 0 < S := by linarith
  have ql : q < 1e5 := by
    apply lt_of_le_of_lt hq
    rw [div_lt_iff₀ (by positivity),fc]
    have le : s^2 ≤ s^4 := by nlinarith [sq_nonneg (s^2-1)]
    unfold R at ab
    linarith only [ab,mul_lt_mul_of_pos_right ph psq,mul_lt_mul_of_pos_right rad psq,
      mul_le_mul_of_nonneg_right area psq.le,mul_le_mul_of_nonneg_left le psS.le,
      mul_pos pv psq]
  exact ⟨ql,by linarith⟩


theorem scaled_steady {N M d : ℝ → ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : ∀ᶠ s in atTop, 0.9 ≤ d s ∧ d s ≤ 1)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0)) (U Z : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ A B, ScaledSteady sv V W r S s U Z (N s) (M s) (d s) A B := by
  have td (c : ℝ) : Tendsto (fun s : ℝ => c/s^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have a := ((td U).add tn).abs
  have b := (((td Z).add tm).sub (td U)).abs
  simp only [zero_add,sub_zero,abs_zero] at a b
  have cp := (power_margins pv lo hi).1
  have ep := (radiation (by positivity) small).1
  filter_upwards [eventually_ge_atTop (1:ℝ),dep,
    a.eventually (gt_mem_nhds (show 0 < 0.01*(core V).bremsPower 10 by positivity)),
    b.eventually (gt_mem_nhds (half_pos ep))] with x hx dx ax bx
  have xp : 0 < x := by linarith
  simp only [← add_div,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos xp)] at ax bx
  apply scaled_losses pv pw pr small area hx lo hi dx.1 dx.2
  · rw [← mul_assoc]; exact (div_lt_iff₀ (sq_pos_of_pos xp)).mp ax
  · linarith only [(div_lt_iff₀ (sq_pos_of_pos xp)).mp bx]


/-- A bound on the low-frequency surface flux and a tight rescaled spectral tail
suffice for the signed net power assumption of scaled_steady. -/
theorem net_power_limit {P τ : ℝ → ℝ} {C : ℝ}
    (tail : Tendsto τ atTop (𝓝 0))
    (cut : ∀ K : ℝ, 0 < K → ∀ᶠ s : ℝ in atTop, |P s| ≤ C*K^3*s+s^2*τ K) :
    Tendsto (fun s : ℝ => P s/s^2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pe
  obtain ⟨K,kp,kh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tail.eventually (gt_mem_nhds (half_pos pe)))).exists
  filter_upwards [cut K kp,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (C*K^3/(ε/2))] with s h ps l
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos ps),
    div_lt_iff₀ (sq_pos_of_pos ps)]
  linarith only [h,mul_lt_mul_of_pos_left ((div_lt_iff₀ (half_pos pe)).mp l) ps,
    mul_lt_mul_of_pos_left kh (sq_pos_of_pos ps)]

end PlasmaLean.Circular.Heat

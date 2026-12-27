/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripCost

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T σ η L R M P : ℝ} {U : ℝ → Y → ℝ} {G : ℝ × Space → ℝ} {ρ : Space → ℝ}

private theorem scalar {b v n d x y u : ℝ}
    (a : 0 ≤ b) (h : b ≤ 1) (v₀ : 0 ≤ v) (n₀ : 0 ≤ n) (y₀ : 0 ≤ y)
    (l : 0 ≤ L) (p : 0 < η) (t : d ≤ x+y+L*η) (m : b*v ≤ rateFactor*u) :
    b*v/η*(d/η + 1 + 1/n) ≤
      (b*v*x + rateFactor * (u*y))/η^2 + ((L+1)*v + v/n)/η := by
  calc
    _ ≤ b*v/η*((x+y+L*η)/η + 1 + 1/n) :=
      mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    _ = (b*v*x + b*v*y)/η^2 + b*((L+1)*v+v/n)/η := by
      simp only [div_eq_mul_inv]
      have q := mul_inv_cancel₀ p.ne'
      linear_combination b*v*L*η⁻¹*q
    _ ≤ _ := by
      rw [← mul_assoc rateFactor]
      exact add_le_add (div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right m y₀)) (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) h) p.le)

theorem cost_le (d : η ≤ 1) (p : 0 < η) (w : Weight η R L M ρ)
    (l : 0 ≤ L) (g : Regular L G) (z : Pair) (h : ‖z.2.2-z.2.1‖ ≤ η) :
    beta z.2.1.1 * ρ z.2.1.2 / η * cost η U z ≤
    (beta z.2.1.1 * ρ z.2.1.2 * delta U G (left z) +
      rateFactor * (beta z.2.2.1 * ρ z.2.2.2 * delta U G (right z))) / η^2 +
      tail L ρ z.2.1.2 / η := by
  unfold cost increment
  rw [abs_div,abs_of_pos p]
  exact scalar (beta_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _)))
    (w.pos _) (norm_nonneg _) (abs_nonneg _) l p (triangle l g z h) (weight_move d w h)

def major (σ η R L : ℝ) (ρ : Space → ℝ) (D : Front.Phase → ℝ) (z : Pair) :=
  let B := Front.band 2 σ η ρ D
  (inside R B (left z) * kernel η z +
    rateFactor * (inside R B (right z) * kernel η z)) / η^2 +
    (inside R (floor σ η (tail L ρ)) (left z) * kernel η z) / η

theorem major_pos (σ : ℝ) (p : 0 < η) (w : Weight η R L M ρ) (l : 0 ≤ L) (z : Pair) :
    0 ≤ major σ η R L ρ (delta U G) z := by
  have a : ∀ x, 0 ≤ inside R (Front.band 2 σ η ρ (delta U G)) x := by
    intro x
    have := beta_pos x.1.2
    have := w.pos x.2
    unfold inside Front.band delta
    split_ifs <;> positivity
  have b : 0 ≤ inside R (floor σ η (tail L ρ)) (left z) := by
    have := w.pos (left z).2
    have := flag_nonneg σ η (left z).1
    unfold inside floor tail
    split <;> positivity
  have := a (left z)
  have := a (right z)
  have := rate_pos
  have : 0 ≤ kernel η z := J_pos _ _
  unfold major
  dsimp only
  positivity

theorem pointwise (d : η ≤ 1) (p : 0 < η) (w : Weight η R L M ρ)
    (l : 0 ≤ L) (g : Regular L G) (a : |σ| = 1) (s : P + 1 ≤ R) (z : Pair) :
    term σ P η ρ U z ≤ major σ η R L ρ (delta U G) z := by
  have h := major_pos (U:=U) (G:=G) σ p w l z
  by_cases j : ‖z.2.1.2‖ < P
  · by_cases r : ‖z.2.2-z.2.1‖ < η
    · by_cases u : |z.1-σ*z.2.1.1| ≤ η
      · have q : |z.2.2.1-z.2.1.1| < η := (norm_fst_le (z.2.2-z.2.1)).trans_lt r
        have m := (norm_snd_le (z.2.2-z.2.1)).trans_lt r
        change ‖z.2.2.2-z.2.1.2‖ < η at m
        have e : ‖z.2.2.2‖ < R := by linarith [norm_sub_norm_le z.2.2.2 z.2.1.2]
        have f : |z.1-σ*z.2.2.1| ≤ 2*η := by
          rw [show z.1-σ*z.2.2.1 = z.1-σ*z.2.1.1-σ*(z.2.2.1-z.2.1.1) by ring]
          exact (abs_sub _ _).trans (by rw [abs_mul,a]; linarith)
        have v := mul_le_mul_of_nonneg_right (cost_le (U:=U) d p w l g z r.le)
          (show 0 ≤ kernel η z from J_pos _ _)
        unfold term base major inside Front.band floor flag left right
        dsimp only
        simp only [ite_eq_left j,ite_eq_left u,
          ite_eq_left (show ‖z.2.1.2‖ < R by linarith),ite_eq_left e,ite_eq_left f,
          ite_eq_left (show |z.1-σ*z.2.1.1| ≤ 2*η by linarith),one_mul]
        exact v.trans_eq (by unfold left right; ring)
      unfold term flag left; rw [ite_eq_right u,zero_mul]; exact h
    have q : kernel η z = 0 := indicator_of_notMem (by simpa using r :
      z.2.2-z.2.1 ∉ ball (0:Y) η) (fun _ => (volume.real (ball (0:Y) η))⁻¹)
    simp only [term,base,ite_eq_left j,q,mul_zero]; exact h
  simp only [term,base,ite_eq_right j,mul_zero]; exact h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair

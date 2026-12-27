/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransversePacket

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {d a h e : Box} {L A t s : ℝ}

theorem weighted_cut (hl : 1 ≤ L) (w : (∫ x, beta x) ≤ L) (n : ℕ)
    (b : ∀ᵐ z : ℝ, ∀ᵐ x, h.val s z x ≤ L*e.val s z x + L*cutoff n) :
    ∀ᵐ z, h.column s z ≤ L*e.column s z + L^2*cutoff n := by
  filter_upwards [b] with z hz
  have i := (e.integ s z).const_mul L
  have j := beta_integrable.mul_const (L*cutoff n)
  have c : (∫ x, beta x*h.val s z x) ≤
      ∫ x, L*(beta x*e.val s z x) + beta x*(L*cutoff n) := by
    apply integral_mono_ae (h.integ s z) (i.add j)
    filter_upwards [hz] with x hx
    exact (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq (by simp only [Pi.add_apply,beta]; ring)
  rw [integral_add i j,integral_const_mul,integral_mul_const] at c
  have p := cutoff_pos n
  have l := zero_lt_one.trans_le hl
  exact c.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right w
    (show 0 ≤ L*cutoff n by positivity)).trans_eq (by ring)))

private theorem assemble {x y v D E R ε : ℝ} (hl : 1 ≤ L) (pr : 0 < R)
    (pa : 0 ≤ A) (pd : 0 ≤ D) (pe : 0 ≤ E)
    (u : x ≤ min (2*L) (D/R)) (u' : y ≤ 2*A) (u'' : R*v ≤ L*E+2*R*(L^2*ε)) :
    x + R*(x+y+v) ≤ 2*L^2*(min 1 (D/R) + D + E + R*(A+ε)) := by
  have l : 1 ≤ L^2 := by nlinarith
  have m : x ≤ 2*L^2*min 1 (D/R) := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ 2*L^2)]
    exact le_min ((u.trans (min_le_left _ _)).trans (by nlinarith))
      ((u.trans (min_le_right _ _)).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have q := (le_div_iff₀ pr).mp (u.trans (min_le_right _ _))
  have f : R*x ≤ 2*L^2*D := by nlinarith
  have g : R*y ≤ 2*L^2*(R*A) := by
    nlinarith [mul_le_mul_of_nonneg_right u' pr.le, mul_le_mul_of_nonneg_right l (mul_nonneg pr.le pa)]
  have j : L*E ≤ 2*L^2*E := mul_le_mul_of_nonneg_right (by nlinarith) pe
  linarith

theorem circle_cost (hl : 1 ≤ L) (w : (∫ x, beta x) ≤ L)
    (bd : (∫ x, beta x)*d.bound ≤ L)
    (n : ℕ) (hs : s ∈ Ioo 0 t) (z : ℝ)
    (id : Integrable (d.column s)) (ia : Integrable (a.column s))
    (ih : Integrable (h.column s)) (ie : Integrable (e.column s))
    (pa : 0 ≤ A) (ma : ∀ᵐ u, a.column s u ≤ A)
    (cut : ∀ᵐ u : ℝ, ∀ᵐ x, h.val s u x ≤ L*e.val s u x + L*cutoff n) :
    circle (packet d a h t) t z s ≤
      2*L^2*(min 1 (d.mass s/(t-s)) + d.mass s + e.mass s + (t-s)*(A+cutoff n)) := by
  rw [circle_packet d a h t hs]
  have pr := sub_pos.mpr hs.2
  exact assemble hl pr pa (integral_nonneg (d.col_pos s)) (integral_nonneg (e.col_pos s))
    (angular id (ae_of_all _ (d.col_pos s))
      (ae_of_all _ (fun u => (d.col_bdd s u).trans bd)) pr z)
    ((angular ia (ae_of_all _ (a.col_pos s)) ma pr z).trans (min_le_left _ _))
    (singular ih ie (ae_of_all _ (e.col_pos s)) (weighted_cut hl w n cut)
      (zero_le_one.trans hl) pr z)

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

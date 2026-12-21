/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameAdvance

/-! # Controlling the real graph after a complex correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}
variable {Y : ℂ → Angles} {L : ℝ}

def CloseGraph (X : ℂ → Angles) (H I : ℝ → ℝ) (d : ℝ) :=
  (∀ t : ℝ, ‖X t - embedPoint (H t,I t)‖ ≤ d) ∧
  (∀ t : ℝ, ‖deriv X t - embedPoint (deriv H t,deriv I t)‖ ≤ d)

theorem Correction.slope (h : Correction P X Y q Ω b σ M K γ e J L)
    (hx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z) (p : 0 < σ)
    {z : ℂ} (hz : |z.im| < b-3*σ) :
    ‖deriv Y z - deriv X z‖ ≤ stepRadius M K e σ / σ := by
  have diff (t : ℂ) (ht : |t.im| < b-2*σ) : DifferentiableAt ℂ (fun u => Y u - X u) t :=
    (h.hol _ ht).sub (hx _ (by linarith))
  have d := strip_deriv p diff h.move (z := z) (by linarith)
  rw [deriv_fun_sub (h.hol _ (by linarith)) (hx _ (by linarith))] at d
  exact d

theorem Correction.close (h : Correction P X Y q Ω b σ M K γ e J L)
    (hx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 3*σ < b)
    {H I : ℝ → ℝ} {d : ℝ} (near : CloseGraph X H I d) :
    CloseGraph Y H I (d + stepRadius M K e σ / σ) := by
  constructor
  · intro t
    have mv := h.move t (by simp; linarith)
    have bd := mv.trans ((le_div_iff₀ p).mpr (mul_le_of_le_one_right
      ((norm_nonneg _).trans mv) u))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X t) _).trans
      ((add_le_add bd (near.1 t)).trans_eq (add_comm _ _))
  · intro t
    have bd := h.slope hx p (z := t) (by simp; linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv X t) _).trans
      ((add_le_add bd (near.2 t)).trans_eq (add_comm _ _))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

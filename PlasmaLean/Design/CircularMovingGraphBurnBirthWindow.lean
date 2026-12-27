/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBirthEvent

/-! # Every accepted alpha lies inside the transfer window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

private theorem young {a : ℝ} (ha : 0 < a) (x y : Space) :
    |2*⟪x,y⟫| ≤ 3*(a*‖x‖^2)+(‖y‖^2/a)/3 := by
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y)
    (show (0:ℝ) ≤ 2 by norm_num)).trans
  field_simp
  nlinarith [sq_nonneg (3*a*‖x‖-‖y‖)]

namespace BirthMass
variable {d t T a n : ℝ} {p : Space × Space} {ω : Space} (h : BirthMass d t a n)
include h

theorem drift_bound (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) :
    a*‖drift d t T a n p‖^2 ≤ 324 := by
  have ha := h.ha
  have hn := h.hn
  have z : a/(a+n)+n/(a+n) = 1 := by field_simp
  have y : a/(a+n) ≤ 0.8 := by linarith [h.fraction.1]
  rw [h.drift_sq,mul_div_left_comm]
  have e := h.recoil_bounds pt p
  nlinarith [e.1,e.2,hp.2]

theorem kick_bound (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) (unit : ‖ω‖ = 1) :
    ‖kick d t T a n p ω‖^2/a ∈ Icc 3500 3721 := by
  have ha := h.ha
  have hn := h.hn
  rw [h.kick_sq pt hp unit,show a*n/(a+n)*(17589+incident T p-recoil d t T a n p)/a =
    n/(a+n)*(17589+incident T p-recoil d t T a n p) by field_simp]
  obtain ⟨b,r⟩ := h.recoil_bounds pt p
  have e : 17587 ≤ 17589+incident T p-recoil d t T a n p := by linarith [hp.2]
  have u : 17589+incident T p-recoil d t T a n p ≤ 17989 := by linarith [hp.2]
  constructor
  · exact le_trans (by norm_num) (mul_le_mul h.fraction.1 e (by norm_num) (by positivity))
  · exact le_trans (mul_le_mul h.fraction.2 u (by linarith) (by norm_num)) (by norm_num)

theorem transfer (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) (unit : ‖ω‖ = 1) :
    alphaEnergy d t T a n p ω ∈ Ioo 1500 6500 := by
  have ha := h.ha
  have hn := h.hn
  have eq : rawAlpha d t T a n p = a*‖drift d t T a n p‖^2 + ‖kick d t T a n p ω‖^2/a := by
    rw [rawAlpha,h.drift_sq,h.kick_sq pt hp unit]
    field_simp
    ring
  have l := abs_le.mp (young ha (drift d t T a n p) (kick d t T a n p ω))
  have b := h.drift_bound pt hp
  obtain ⟨z,y⟩ := h.kick_bound pt hp unit
  rw [h.alpha_expansion pt hp unit,eq]
  constructor <;> linarith

end BirthMass

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBirthMean

/-! # Momentum and energy of the two outgoing particles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

def drift (d t T a n : ℝ) (p : Space × Space) :=
  (a+n)⁻¹ • impulse d t T p

def kick (d t T a n : ℝ) (p : Space × Space) (ω : Space) :=
  √(a*n/(a+n)*(17589+incident T p-recoil d t T a n p)) • ω

def alphaV (d t T a n : ℝ) (p : Space × Space) (ω : Space) :=
  drift d t T a n p + a⁻¹ • kick d t T a n p ω

def neutronV (d t T a n : ℝ) (p : Space × Space) (ω : Space) :=
  drift d t T a n p - n⁻¹ • kick d t T a n p ω

def alphaEnergy (d t T a n : ℝ) (p : Space × Space) (ω : Space) :=
  a*‖alphaV d t T a n p ω‖^2

def neutronEnergy (d t T a n : ℝ) (p : Space × Space) (ω : Space) :=
  n*‖neutronV d t T a n p ω‖^2

namespace BirthMass

variable {d t T a n : ℝ} {p : Space × Space} {ω : Space} (h : BirthMass d t a n)
include h

theorem momentum (T : ℝ) (p : Space × Space) (ω : Space) :
    a • alphaV d t T a n p ω + n • neutronV d t T a n p ω = impulse d t T p := by
  have ha := h.ha
  have hn := h.hn
  rw [alphaV,neutronV,smul_add,smul_sub,smul_inv_smul₀ ha.ne',smul_inv_smul₀ hn.ne']
  calc
    _ = (a+n) • drift d t T a n p := by rw [add_smul]; abel
    _ = _ := smul_inv_smul₀ (by positivity : a+n ≠ 0) _

theorem drift_sq (T : ℝ) (p : Space × Space) :
    ‖drift d t T a n p‖^2 = recoil d t T a n p/(a+n) := by
  have ha := h.ha
  have hn := h.hn
  unfold drift recoil
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  field_simp

theorem kick_sq (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) (unit : ‖ω‖ = 1) :
    ‖kick d t T a n p ω‖^2 = a*n/(a+n)*(17589+incident T p-recoil d t T a n p) := by
  have ha := h.ha
  have hn := h.hn
  have u : 0 < 17589+incident T p-recoil d t T a n p := by
    linarith [(h.recoil_bounds pt p).2,hp.2]
  rw [kick,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity)]

theorem alpha_expansion (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) (unit : ‖ω‖ = 1) :
    alphaEnergy d t T a n p ω = rawAlpha d t T a n p +
      2*⟪drift d t T a n p,kick d t T a n p ω⟫ := by
  have ha := h.ha
  have hn := h.hn
  rw [alphaEnergy,alphaV,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,h.kick_sq pt hp unit,h.drift_sq,rawAlpha]
  field_simp
  ring

theorem conservation (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) (unit : ‖ω‖ = 1) :
    alphaEnergy d t T a n p ω + neutronEnergy d t T a n p ω = 17589 + incident T p := by
  have ha := h.ha
  have hn := h.hn
  rw [h.alpha_expansion pt hp unit,neutronEnergy,neutronV,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    h.kick_sq pt hp unit,h.drift_sq,rawAlpha]
  field_simp
  ring

end BirthMass

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

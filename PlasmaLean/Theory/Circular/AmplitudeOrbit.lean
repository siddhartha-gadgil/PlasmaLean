/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.TrappedBirthBand

/-! # Constant field-amplitude scaling of the Littlejohn equations -/

public section
namespace PlasmaLean.Contract
open Filter Set Real
open scoped Topology

open PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Kinetic.GCLittlejohn

variable {k : ℝ}

theorem amplitude_bhat (B : Space → Space) (hk : 0 < k) :
    bhat (k • B) = bhat B := by
  funext x
  simp only [bhat,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_inv_rev,
    smul_smul,mul_assoc,inv_mul_cancel₀ hk.ne',mul_one]

theorem amplitude_Bstar (B : Space → Space) (hk : 0 < k) (m q v : ℝ) (x : Space) :
    Bstar m q (k • B) v x = k • Bstar m (k*q) B v x := by
  have eq : k*(m*v/(k*q)) = m*v/q := by
    rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hk.ne']
  simp only [Bstar,curlb,amplitude_bhat B hk,Pi.smul_apply,smul_add,smul_smul,eq]

theorem amplitude_BstarPar (B : Space → Space) (hk : 0 < k) (m q v : ℝ) (x : Space) :
    BstarPar m q (k • B) v x = k * BstarPar m (k*q) B v x := by
  rw [BstarPar,BstarPar,amplitude_bhat B hk,amplitude_Bstar B hk,real_inner_smul_right]

theorem amplitude_gradAbsB (B : Space → Space) (hk : 0 < k) (x : Space) :
    gradAbsB (k • B) x = k • gradAbsB B x := by
  let _ : Invertible k := invertibleOfNonzero hk.ne'
  have eq : (fun y => ‖(k • B) y‖) = k • fun y => ‖B y‖ := by
    funext y
    simp [norm_smul,abs_of_pos hk]
  rw [gradAbsB,gradAbsB,gradient,gradient,eq,fderiv_const_smul_of_invertible,map_smul]

theorem amplitude_velocity (B : Space → Space) (hk : 0 < k) (m q μ : ℝ) :
    littlejohnVelocity (k • B) m q (μ/k) = littlejohnVelocity B m (k*q) μ := by
  funext y
  simp only [littlejohnVelocity,amplitude_BstarPar B hk,amplitude_Bstar B hk,
    amplitude_bhat B hk,amplitude_gradAbsB B hk,cross_smul_right,
    real_inner_smul_left,real_inner_smul_right,mul_inv_rev]
  congr 1
  · rw [smul_comm y.2 k,smul_comm (μ/k/q) k,← smul_add,← mul_smul,
      mul_assoc,inv_mul_cancel₀ hk.ne',mul_one,div_mul_eq_div_div]
  · simp only [div_eq_mul_inv]
    field_simp

theorem amplitude_orbit (B : Space → Space) (hk : 0 < k) (m q μ : ℝ)
    (x : Space) (v : ℝ) (γ : ℝ → Space × ℝ) (T : ℝ) :
    GCBirthOrbitOn (k • B) m q (x,v,μ/k) γ T ↔
      GCBirthOrbitOn B m (k*q) (x,v,μ) γ T := by
  simp only [GCBirthOrbitOn,amplitude_velocity B hk]

end PlasmaLean.Contract

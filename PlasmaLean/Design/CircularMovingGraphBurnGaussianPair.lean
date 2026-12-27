/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnGaussianRadial
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-! # Separation of relative and center-of-mass kinetic energies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

/-- d and t denote the kinetic coefficients, i.e. the two masses divided
by twice the joule value of one keV for velocities in SI units. -/
def relative (d t : ℝ) (p : Space × Space) := d*t/(d+t)*‖p.1-p.2‖^2

def center (d t : ℝ) (p : Space × Space) := ‖d • p.1+t • p.2‖^2/(d+t)

def incoming (d t T : ℝ) (p : Space × Space) :=
  gasMax (d/T) p.1 * gasMax (t/T) p.2

variable {d t T : ℝ}

theorem incoming_mass (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) :
    (∫ p, incoming d t T p) = 1 := by
  unfold incoming
  rw [show (volume : Measure (Space × Space)) = volume.prod volume by rfl,
    integral_prod_mul (gasMax (d/T)) (gasMax (t/T)),gasMax_mass (div_pos hd hT),gasMax_mass (div_pos ht hT),mul_one]

theorem kinetic_sum (hd : 0 < d) (ht : 0 < t) (p : Space × Space) :
    relative d t p + center d t p = d*‖p.1‖^2+t*‖p.2‖^2 := by
  rw [relative,center,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hd,abs_of_pos ht]
  field_simp
  ring

def normal (d t T : ℝ) : (Space × Space) →ₗ[ℝ] (Space × Space) :=
  let x := LinearMap.fst ℝ Space Space
  let y := LinearMap.snd ℝ Space Space
  (√(d*t/(d+t)/T) • (x-y)).prod (√(1/((d+t)*T)) • (d • x+t • y))

theorem normalized (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) (p : Space × Space) :
    ‖(normal d t T p).1‖^2 = relative d t p/T ∧
    ‖(normal d t T p).2‖^2 = center d t p/T := by
  change ‖√(d*t/(d+t)/T) • (p.1-p.2)‖^2 = _ ∧
    ‖√(1/((d+t)*T)) • (d • p.1+t • p.2)‖^2 = _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _),mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ d*t/(d+t)/T),
    Real.sq_sqrt (by positivity : 0 ≤ 1/((d+t)*T)),relative,center]
  constructor <;> field_simp


private theorem weight (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) (p : Space × Space) :
    incoming d t T p = gasZ 1^2/(gasZ (d/T)*gasZ (t/T)) *
      incoming 1 1 1 (normal d t T p) := by
  have e : -(d/T)*‖p.1‖^2 + -(t/T)*‖p.2‖^2 =
      -(relative d t p/T) + -(center d t p/T) := by
    linear_combination (kinetic_sum hd ht p) / T
  simp only [incoming,gasMax,div_self one_ne_zero,neg_one_mul,div_mul_div_comm,
    ← exp_add,(normalized hd ht hT p).1,(normalized hd ht hT p).2,e]
  have z := gasZ_pos (show (0:ℝ)<1 by norm_num)
  have z₁ := gasZ_pos (div_pos hd hT)
  have z₂ := gasZ_pos (div_pos ht hT)
  field_simp

private theorem scaled (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (k : Space × Space → ℝ) :
    (∫ p, incoming d t T p*k (normal d t T p)) =
      (gasZ 1^2/(gasZ (d/T)*gasZ (t/T))*|LinearMap.det (normal d t T)|⁻¹) *
      (∫ p, incoming 1 1 1 p*k p) := by
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    change ((volume : Measure Space).prod volume).IsAddHaarMeasure
    infer_instance
  simp_rw [weight hd ht hT,mul_assoc]
  rw [integral_const_mul,Measure.integral_comp_linearMap (volume : Measure (Space × Space))
    (fun p => incoming 1 1 1 p*k p) (normal d t T),smul_eq_mul]

theorem normalize (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (k : Space × Space → ℝ) :
    (∫ p, incoming d t T p*k (normal d t T p)) =
    ∫ p, incoming 1 1 1 p*k p := by
  have e := scaled hd ht hT (fun _ => 1)
  simp only [mul_one,incoming_mass hd ht hT,incoming_mass zero_lt_one zero_lt_one zero_lt_one] at e
  rw [scaled hd ht hT,← e,one_mul]

/-- Joint relative and center-of-mass energy law, tested against any product. -/
theorem factor (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) (g k : ℝ → ℝ) :
    (∫ p, incoming d t T p * (g (relative d t p) * k (center d t p))) =
      (∫ y in Ioi (0:ℝ), gammaWeight y*g (T*y)) *
      (∫ z in Ioi (0:ℝ), gammaWeight z*k (T*z)) := by
  have e := normalize hd ht hT (fun p => g (T*‖p.1‖^2) * k (T*‖p.2‖^2))
  simp only [(normalized hd ht hT _).1,(normalized hd ht hT _).2,mul_div_cancel₀ _ hT.ne'] at e
  rw [e,← radial (fun y => g (T*y)),← radial (fun y => k (T*y))]
  rw [show (volume : Measure (Space × Space)) = volume.prod volume by rfl,← integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp only [incoming,div_self one_ne_zero]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

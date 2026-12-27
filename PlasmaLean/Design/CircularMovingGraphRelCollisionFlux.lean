/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionInvariant

/-! # Lab flux for the relativistic collision and its Gaussian comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

namespace Incident

variable (i : Incident)

/-- Lab flux multiplier per pair of lab number densities, in metres per second.
This is the factor multiplying the accepted cross section. -/
def flux : ℝ := 299792458 *
  (Real.sqrt ((H D i.pD * H T i.pT - ⟪i.pD,i.pT⟫)^2 - D^2*T^2) / (H D i.pD * H T i.pT))

/-- Classical comparison multiplier in the same units. -/
def speed : ℝ := 299792458*‖i.u-i.v‖

/-- Positive scaled energy denominator and its upper bound. -/
theorem gamma_product : gamma i.u * gamma i.v ∈ Icc 1 1.000214 := by
  constructor
  · simpa using mul_le_mul (gamma_ge i.u) (gamma_ge i.v) zero_le_one
      (zero_le_one.trans (gamma_ge i.u))
  · linarith only [sq_nonneg (gamma i.u-gamma i.v),gamma_sq i.u,gamma_sq i.v,
      incident_ball masses.1 i.deuterium,incident_ball masses.2.1 i.tritium]

/-- Dimensionless Minkowski product of the two incident four-velocities. -/
theorem minkowski : gamma i.u*gamma i.v - ⟪i.u,i.v⟫ = 1+i.d/2 := by
  rw [d,norm_sub_sq_real]
  linarith only [gamma_sq i.u,gamma_sq i.v]

/-- Factoring the lab flux into the invariant and the two gamma factors.
The formula involves no division by the relative momentum. -/
theorem flux_eq :
    i.flux = 299792458 * (Real.sqrt (i.d*(1+i.d/4)) / (gamma i.u*gamma i.v)) := by
  have m := mul_pos positive.1 positive.2.1
  have q : (H D i.pD * H T i.pT - ⟪i.pD,i.pT⟫)^2 - D^2*T^2 =
      (D*T)^2 * (i.d*(1+i.d/4)) := by
    rw [pD,pT,H_scaled positive.1,H_scaled positive.2.1,real_inner_smul_left,
      real_inner_smul_right]
    have s : D*gamma i.u*(T*gamma i.v)-D*(T*⟪i.u,i.v⟫) = D*T*(1+i.d/2) := by
      rw [← i.minkowski]
      ring
    rw [s]
    ring
  have e : H D i.pD * H T i.pT = D*T*(gamma i.u*gamma i.v) := by
    rw [pD,pT,H_scaled positive.1,H_scaled positive.2.1]
    ring
  rw [flux,q,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq m.le,e,mul_div_mul_left _ _ m.ne']

/-- Uniform multiplier bounds, including zero at coincidence. -/
theorem flux_bounds : i.flux ∈ Icc (0.9995*i.speed) (1.0005*i.speed) := by
  have j : 0 < gamma i.u*gamma i.v := zero_lt_one.trans_le i.gamma_product.1
  have s := i.d_nonneg
  have t := i.d_bounds.2.trans i.relative_sq
  have low : 0.9995*‖i.u-i.v‖ ≤ Real.sqrt (i.d*(1+i.d/4))/(gamma i.u*gamma i.v) := by
    rw [le_div_iff₀ j]
    apply Real.le_sqrt_of_sq_le
    have a := mul_le_mul_of_nonneg_left i.gamma_product.2
      (by positivity : 0 ≤ 0.9995*‖i.u-i.v‖)
    have b := pow_le_pow_left₀ (by positivity) a 2
    linarith only [b,i.d_bounds.1,sq_nonneg i.d,sq_nonneg ‖i.u-i.v‖]
  have high : Real.sqrt (i.d*(1+i.d/4))/(gamma i.u*gamma i.v) ≤ 1.0005*‖i.u-i.v‖ := by
    rw [div_le_iff₀ j,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have a := mul_le_mul_of_nonneg_left i.gamma_product.1
      (by positivity : 0 ≤ 1.0005*‖i.u-i.v‖)
    have b := pow_le_pow_left₀ (by positivity) a 2
    linarith only [b,mul_le_mul_of_nonneg_right t s,i.d_bounds.2,sq_nonneg ‖i.u-i.v‖]
  rw [flux_eq,speed]
  constructor <;> linarith only [low,high]

/-- Ratio form on the active support. -/
theorem flux_ratio (active : i.Accepted) :
    0 < i.speed ∧ i.flux/i.speed ∈ Icc 0.9995 1.0005 := by
  have n : ‖i.u-i.v‖ ≠ 0 := by
    intro z
    have e := (i.comparison active).1.1
    rw [E₀,z] at e
    norm_num at e
  have p : 0 < i.speed := mul_pos (by norm_num) (lt_of_le_of_ne (norm_nonneg _) n.symm)
  exact ⟨p,(le_div_iff₀ p).mpr i.flux_bounds.1,(div_le_iff₀ p).mpr i.flux_bounds.2⟩

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionLab

/-! # Full directional product support and the launch covariance enclosure -/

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

/-- Emission anisotropy contributes at most 108 times the square root of the
collective kinetic energy, independently of the incident pair and direction. -/
theorem deviation (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    |i.alphaK ω - i.alphaMean| ≤ 108*Real.sqrt (i.I-i.E) := by
  have p := i.W_pos
  have k := i.center_momentum a
  have d := abs_real_inner_le_norm i.P ω
  rw [u,mul_one] at d
  rw [i.alpha_formula a u,add_sub_cancel_left,abs_mul,abs_of_pos (div_pos k.1 p)]
  have q : kstar i.W/i.W*3070 ≤ 108 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith only [k.2,i.W_lower,masses.2.2.1.1]
  refine (mul_le_mul_of_nonneg_left (d.trans i.momentum_bound) (div_pos k.1 p).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg _)

/-- Affine enclosure for the mean birth energy in terms of actual frame energies. -/
theorem mean_bounds (a : i.Accepted) :
    i.alphaMean ∈ Ioo (3560.85+0.2035*i.E+0.7964*(i.I-i.E))
      (3560.86+0.2036*i.E+0.7965*(i.I-i.E)) := by
  obtain ⟨l,u⟩ := i.alpha_affine a
  obtain ⟨p,q⟩ := i.alpha_share a
  exact ⟨add_lt_add_of_lt_of_le l (mul_le_mul_of_nonneg_right p.le i.center.2.2.1),
    add_lt_add_of_lt_of_le u (mul_le_mul_of_nonneg_right q.le i.center.2.2.1)⟩

/-- All lab alpha births lie strictly inside the fast-transfer window. The lower
estimate retains the positive collective energy term at large lab momentum. -/
theorem alpha_window (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.alphaK ω ∈ Ioo 1700 6100 := by
  obtain ⟨p,q⟩ := abs_le.mp (i.deviation a u)
  obtain ⟨l,v⟩ := i.mean_bounds a
  have r : Real.sqrt (i.I-i.E) ≤ 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [i.center.2.2.2]⟩
  have b := sq_nonneg (Real.sqrt (i.I-i.E)-20)
  have e := Real.sq_sqrt i.center.2.2.1
  constructor
  · linarith only [p,l,r,b,e,a.1]
  · linarith only [q,v,r,a.2,i.center.2.2.2]

/-- The same collision bounds the kinetic neutron energy. -/
theorem neutron_window (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.neutronK ω ∈ Ioo 11489 16290 := by
  obtain ⟨l,v⟩ := i.alpha_window a u
  constructor <;> linarith only [i.kinetic_sum a u,l,v,Q_bounds.1,Q_bounds.2,
    i.lab_bounds.1.1,i.lab_bounds.1.2]

/-- Affine majorant and absolute error needed for the launch covariance comparison.
The constants matter because the 3500 keV cap is imposed on every time prefix. -/
theorem excess (a : i.Accepted) :
    0 < i.alphaMean-3500 ∧
    i.alphaMean-3500 ≤ 60.86+0.204*i.E₀+0.797*i.Z+0.025 ∧
    |(i.alphaMean-3500)-(60.86+0.204*i.E₀+0.797*i.Z)| ≤ 0.4 := by
  obtain ⟨l,v⟩ := i.mean_bounds a
  obtain ⟨e,z,y⟩ := i.comparison a
  obtain ⟨p,q⟩ := abs_lt.mp y
  obtain ⟨r,s⟩ := i.energy_ratio
  refine ⟨by linarith only [l,i.center.1,i.center.2.2.1],?_,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [l,v,e.1,e.2,z.1,z.2,p,q,r,s]

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

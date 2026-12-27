/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialMomentum

/-! # Current, pressure and particle readouts of the two physical fuel laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t m : ℝ} {u v : ℝ → Space → ℝ}

/-- All physical momentum tests use the same survivor measure. -/
theorem survivor_test (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1)
    {F : Space → ℝ} (mf : Measurable F) :
    (∫ p, F p ∂survivorLaw ht m u t) =
      (∫ z, F (fuelMomentum m θ z)*u t z ∂law ht)/2 := by
  rw [survivorLaw,integral_map (fuelMomentum_measurable _ _).aemeasurable
    mf.aestronglyMeasurable,survivors,integral_withDensity_eq_integral_toReal_smul
      (me.div_const 2).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have p : 0 ≤ u t z := (by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1
  simp only [ENNReal.toReal_ofReal (div_nonneg p (by norm_num : (0:ℝ) ≤ 2)),smul_eq_mul]
  ring

/-- All tests of true fuel kinetic energy are unchanged by the bounded
extension used to differentiate the depletion trajectory. -/
theorem survivor_energy_test (ht : θ ∈ Icc (15:ℝ) 15.01)
    (pm : 0 < m) (hm : 1875000 < restEnergy m)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1)
    {g : ℝ → ℝ} (mg : Measurable g) :
    (∫ p, g (shellK (restEnergy m) p) ∂survivorLaw ht m u t) =
      fuelEnergy (law ht) (fun z => g (fuelK m θ z)) u t := by
  have r : 0 < restEnergy m := by linarith only [hm]
  have pt : 0 < θ := by linarith only [ht.1]
  refine (survivor_test ht m me b (mg.comp (shellK_smooth r).continuous.measurable)).trans ?_
  unfold fuelEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [fuel_support ht] with z hz
  simp only [Function.comp_apply,momentum_energy r,fuelK_eq pm hm pt hz]

/-- Number and both energy tests in physical momentum coordinates. -/
theorem survivor_readout (ht : θ ∈ Icc (15:ℝ) 15.01)
    (pm : 0 < m) (hm : 1875000 < restEnergy m)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1) :
    let ρ := survivorLaw ht m u t
    ρ.real univ = fuelCount ht u t ∧
    (∫ p, shellK (restEnergy m) p ∂ρ) = fuelEnergy (law ht) (fuelK m θ) u t ∧
    (∫ p, restEnergy m*‖Profile.speedVector (restEnergy m) p‖^2/2 ∂ρ) =
      fuelEnergy (law ht) (fuelV m θ) u t := by
  have h := survivor_test ht m me b (F := fun _ => 1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one,one_mul] at h
  refine ⟨h,survivor_energy_test ht pm hm me b measurable_id,?_⟩
  simp_rw [← (Profile.physical_pair (restEnergy m) _).2]
  exact survivor_energy_test ht pm hm me b (g := velocityAt (restEnergy m))
    (by unfold velocityAt; fun_prop)

/-- One physical fuel law, with the survival weighting and the true abundance. -/
theorem survivor_law (ht : θ ∈ Icc (15:ℝ) 15.01)
    (pm : 0 < m) (hm : 1875000 < restEnergy m)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1)
    (h : ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ z, u t (e z) = u t z) :
    MomentumLaw (survivorLaw ht m u t) (restEnergy m)
      (fuelEnergy (law ht) (fuelU m θ) u t) := by
  have := survivorLaw_finite ht m me b
  refine momentum_law (survivorLaw_spherical ht m me h) (by linarith only [hm])
    (survivorLaw_support ht pm hm me) ?_
  exact survivor_energy_test ht pm hm me b (g := pressureAt (restEnergy m))
    (by unfold pressureAt; fun_prop)

/-- The two gases actually solving the coupled depletion problem have
vanishing current and the stated scalar pressure at every pulse time. -/
theorem fuel_laws (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (h : t ∈ Icc (0:ℝ) 10) :
    MomentumLaw (survivorLaw ht Bosch.D u t) Collision.D
      (fuelEnergy (law ht) (fuelU Bosch.D θ) u t) ∧
    MomentumLaw (survivorLaw ht Bosch.Tm v t) Collision.T
      (fuelEnergy (law ht) (fuelU Bosch.Tm θ) v t) :=
  ⟨survivor_law ht (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1
    (d.du t h).1 (d.fraction h) (fun e => (survivor_rotate ht d h e).1),
    survivor_law ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.masses.2.1
      (d.dv t h).1 (d.flip.fraction h) (fun e => (survivor_rotate ht d h e).2)⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

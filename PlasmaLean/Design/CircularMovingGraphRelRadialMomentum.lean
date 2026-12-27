/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialProfile

/-! # Physical momentum measures of the two surviving fuels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Physical three-momentum of an ion at one standard draw, in keV/c. -/
def fuelMomentum (m θ : ℝ) (z : Space) := restEnergy m • scaled m θ z

/-- Preimage law on standard draws, including the initial abundance of one
half and the individual survival probabilities. -/
def survivors {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) (f : Space → ℝ) : Measure Space :=
  (law ht).withDensity (fun z => ENNReal.ofReal (f z/2))

/-- Physical momentum measure of one fuel at the given time. -/
def survivorLaw {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (u : ℝ → Space → ℝ) (t : ℝ) : Measure Space :=
  (survivors ht (u t)).map (fuelMomentum m θ)

variable {θ m t : ℝ} {u : ℝ → Space → ℝ}

/-- The momentum map is measurable, including outside the support. -/
theorem fuelMomentum_measurable (m θ : ℝ) : Measurable (fuelMomentum m θ) := by
  unfold fuelMomentum scaled
  fun_prop

/-- The kinetic energy of the pushforward is the actual lab kinetic energy. -/
theorem momentum_energy (hm : 0 < restEnergy m) (θ : ℝ) (z : Space) :
    shellK (restEnergy m) (fuelMomentum m θ z) =
      Collision.K (restEnergy m) (scaled m θ z) := by
  change Collision.H (restEnergy m) (restEnergy m • scaled m θ z)-restEnergy m = _
  rw [Collision.H_scaled hm,Collision.K]
  ring

/-- The lab velocity is momentum divided by total lab energy. -/
theorem momentum_velocity (hm : 0 < restEnergy m) (θ : ℝ) (z : Space) :
    Profile.speedVector (restEnergy m) (fuelMomentum m θ z) = velocity m θ z := by
  rw [Profile.speedVector,momentum_energy hm,Collision.K,
    show restEnergy m+restEnergy m*(Collision.gamma (scaled m θ z)-1) =
      restEnergy m*Collision.gamma (scaled m θ z) by ring,
    fuelMomentum,smul_smul,velocity]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hm.ne',mul_one]

/-- The pushforward is finite for every measurable survival fraction. -/
theorem survivorLaw_finite (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1) :
    IsFiniteMeasure (survivorLaw ht m u t) := by
  have i : Integrable (u t) (law ht) := by
    refine .of_bound me.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1)]
    exact (b z).2
  have : IsFiniteMeasure (survivors ht (u t)) :=
    isFiniteMeasure_withDensity_ofReal (i.div_const 2).hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

/-- Common orthogonal invariance survives reweighting and the physical
momentum pushforward. -/
theorem survivorLaw_spherical (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ)
    (me : Measurable (u t))
    (h : ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ z, u t (e z) = u t z) :
    Spherical (survivorLaw ht m u t) := by
  intro e
  have b : MeasurePreserving e (survivors ht (u t)) (survivors ht (u t)) :=
    invariant_density e (law_rotate e ht) (me.div_const 2).ennreal_ofReal
      (fun z => by rw [h e z])
  have c : e ∘ fuelMomentum m θ = fuelMomentum m θ ∘ e := by
    funext z
    simp only [Function.comp_apply,fuelMomentum,scaled_rotate,map_smul]
  refine ⟨b.measurable,?_⟩
  rw [survivorLaw,Measure.map_map b.measurable (fuelMomentum_measurable _ _),c,
    ← Measure.map_map (fuelMomentum_measurable _ _) b.measurable,b.map_eq]

/-- The pushed-forward measure retains the 200 keV cutoff in true energy. -/
theorem survivorLaw_support (ht : θ ∈ Icc (15:ℝ) 15.01)
    (pm : 0 < m) (hm : 1875000 < restEnergy m) (me : Measurable (u t)) :
    ∀ᵐ p ∂survivorLaw ht m u t, shellK (restEnergy m) p ≤ 200 := by
  have r : 0 < restEnergy m := by linarith only [hm]
  have pt : 0 < θ := by linarith only [ht.1]
  refine (ae_map_iff (fuelMomentum_measurable _ _).aemeasurable
    (measurableSet_le (shellK_smooth r).continuous.measurable measurable_const)).mpr ?_
  refine (ae_withDensity_iff (me.div_const 2).ennreal_ofReal).mpr ?_
  filter_upwards [fuel_support ht] with z hz _
  rw [momentum_energy r,← fuelK_eq pm hm pt hz]
  exact (fuel_order hm θ z).2.2.2.1

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

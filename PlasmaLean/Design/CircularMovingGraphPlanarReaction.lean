/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarFieldEnergy
public import PlasmaLean.Design.CircularMovingGraphRelGateRaw
public import PlasmaLean.Design.CircularMovingGraphRelGateBudget
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLaw

/-! # Uniform charged power estimate for the activated reaction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

private def chargedEnergy (i : Fin 6) (x : Space) := if i = 5 then 0 else cost (i,x)

private def chargedUnit (i : Fin 6) (_ : Space) : ℝ := if i = 5 then 0 else 1

private theorem chargedEnergy_cont (i : Fin 6) : Continuous (chargedEnergy i) := by
  unfold chargedEnergy
  by_cases h : i = 5
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (shellK_smooth (masses_pos i)).continuous

theorem weight_cont (i : Fin 6) : Continuous (fun x => weight (i,x)) := by
  by_cases h : i = 5
  · simpa only [weight,ite_eq_left h] using (continuous_const : Continuous (fun _ : Space => (0:ℝ)))
  · simp only [weight,ite_eq_right h]
    exact continuous_const.add (shellK_smooth (masses_pos i)).continuous

variable (P : Parameters) (u : Fiber 1) (θ : Activation 1) (t : ℝ)

/-- Removing fuel can only decrease the charged kinetic source. -/
private theorem activated_power :
    (∫ y, activated P (Or.inl rfl) θ t u y * chargedEnergy y.1 y.2 ∂Species.μ) ≤
      θ.value t u * birthK P u := by
  let hp : (1 : ℝ≥0∞) = 1 ∨ (1 : ℝ≥0∞) = 2 := Or.inl rfl
  rw [integral_prod _ (activated_integrable P u hp θ t chargedEnergy_cont),integral_count,
    birthK_eq]
  have a (i : Fin 6) := activated_integral P hp θ t u i (chargedEnergy i)
  simp_rw [a]
  have d : 0 ≤ ∫ x, Kernel.Local.Reaction.density P takeD u x * shellK Collision.D x :=
    integral_nonneg_of_ae (by
      filter_upwards [(outlet_D.regular P u).2.2.nonneg] with x h
      exact mul_nonneg h (shellK_nonneg _ _))
  have r : 0 ≤ ∫ x, Kernel.Local.Reaction.density P takeT u x * shellK Collision.T x :=
    integral_nonneg_of_ae (by
      filter_upwards [(outlet_T.regular P u).2.2.nonneg] with x h
      exact mul_nonneg h (shellK_nonneg _ _))
  simp [Fin.sum_univ_succ,integral_neg,chargedEnergy,cost,Species.masses,
    fun x => (net_slots P u x).1, fun x => (net_slots P u x).2.1,
    fun x => (net_slots P u x).2.2.1, fun x => (net_slots P u x).2.2.2.1,
    fun x => (net_slots P u x).2.2.2.2.1]
  rw [show Kernel.kineticTest Collision.A = shellK Collision.A by rfl]
  linarith only [mul_nonneg (θ.bound t u).1 d,mul_nonneg (θ.bound t u).1 r]

/-- Each accepted reaction loses one charged particle. The surviving charged
product carries at most 3900 keV, independently of the outer momentum cap. -/
theorem activated_inventory :
    (∫ y, activated P (Or.inl rfl) θ t u y * weight y ∂Species.μ) ≤ 3899 * P.rate := by
  have c : ∀ i, Continuous (chargedUnit i) := fun _ => continuous_const
  have h : ∀ y ∈ Kernel.Local.active P.c, increment chargedUnit y = -1 := by
    intros
    change (1:ℝ) + 0 - (1+1) = -1
    norm_num
  have split (y : Species.Momentum) : weight y = chargedUnit y.1 y.2 + chargedEnergy y.1 y.2 := by
    by_cases n : y.1 = 5 <;> simp [weight,chargedUnit,chargedEnergy,n]
  simp_rw [split,mul_add]
  rw [integral_add (activated_integrable P u (Or.inl rfl) θ t c)
    (activated_integrable P u (Or.inl rfl) θ t chargedEnergy_cont),
    activated_balance P u (Or.inl rfl) θ t c h]
  have r : θ.value t u * events P u ≤ P.rate := (mul_le_of_le_one_left
    (events_bound P u).1 (θ.bound t u).2).trans (events_bound P u).2
  linarith only [r,activated_power P u θ t,
    mul_le_mul_of_nonneg_left (moment_bounds P u).2.1.2 (θ.bound t u).1]

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar

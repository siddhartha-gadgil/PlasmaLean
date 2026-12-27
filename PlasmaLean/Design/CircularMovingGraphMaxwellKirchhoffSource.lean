/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffFields
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
open Vacuum
open scoped ContDiff

open Bath.Burn.Rel.Flight.Species

open Bath.Burn.Rel.Flight
variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)

def localJ (f : Total) (x : Space) := ∫ y, k.f (x-y) • readE (current m q pm f y)
def localQ (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel) (f : Total) (x : Space) :=
  ∫ y, Species.density q f y * k.f (x-y)

theorem charge_int (f : Total) : Integrable (Species.density q f) := by
  have i : Integrable (fun z : Phase => f z * q z.2.1) ν := by
    refine ((L1.integrable_coeFn f).norm.mul_const ‖q‖).mono'
      ((Lp.aestronglyMeasurable f).mul (((continuous_of_discreteTopology : Continuous q).comp
        (continuous_fst.comp continuous_snd)).aestronglyMeasurable)) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  exact i.integral_prod_left

theorem boundK : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖k.f x‖ ≤ M := by
  obtain ⟨M,h⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  exact ⟨|M|,abs_nonneg _,fun x => (h x).trans (le_abs_self _)⟩

theorem source_current (f : Total) :
    ∀ᵐ x, (-k.source (current m q pm f)) x = -injection (localJ m q pm k f x) := by
  have h : ∀ᵐ y, injection (readE (current m q pm f y)) = current m q pm f y := by
    filter_upwards [current_eq m q pm f,(weighted_int m q pm f).prod_right_ae] with y e a
    have l : Integrable (fun z : Species.Momentum => f (y,z) • Species.weight m q z) μ := a
    rw [e,← readE.integral_comp_comm l,← injection.integral_comp_comm (readE.integrable_comp l)]
    apply integral_congr_ae
    filter_upwards with z
    rw [map_smul,map_smul,Species.weight,map_smul,map_smul]
    rfl
  obtain ⟨M,_,a⟩ := boundK k
  filter_upwards [k.source_ae (current m q pm f),Lp.coeFn_neg (k.source (current m q pm f))]
    with x e b
  have j := readE.integrable_comp (L1.integrable_coeFn (current m q pm f))
  have i : Integrable (fun y => k.f (x-y) • readE (current m q pm f y)) :=
    j.bdd_smul M (k.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => a _)
  rw [b,Pi.neg_apply,e,localJ,← injection.integral_comp_comm i]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y l
  rw [map_smul,l]


theorem source_charge (f : Total) (φ : ScalarTest) (h : HasCompactSupport (⇑φ)) :
    Species.charge q f (k.mollify φ h) = ∫ x, localQ q k f x • conj (φ x) := by
  obtain ⟨M,_,a⟩ := boundK k
  have i := charge_int q f
  have j : Integrable (Function.uncurry (fun y x => Species.density q f y •
      conj (k.f (x-y) • φ x))) (volume.prod volume) := by
    have s := (i.norm.mul_const M).mul_prod (show Integrable (⇑φ) volume from φ.integrable).norm
    have c := k.smooth.continuous
    have d := φ.continuous
    have r : Continuous (fun z : Space × Space => conj (k.f (z.2-z.1) • φ z.2)) := by fun_prop
    refine s.mono' ((i.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul r.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry_def,norm_smul,RCLike.norm_conj,← mul_assoc]
    gcongr
    exact a _
  rw [charge_density]
  have e (y : Space) : k.mollify φ h y = ∫ x, k.f (x-y) • φ x := by
    change convolution k.f (⇑φ) (ContinuousLinearMap.lsmul ℝ ℝ) volume y = _
    rw [← convolution_flip]
    apply integral_congr_ae
    filter_upwards with x
    rw [← k.even (x-y),neg_sub]
    rfl
  simp_rw [e,← integral_conj,← integral_smul]
  rw [integral_integral_swap j]
  apply integral_congr_ae
  filter_upwards with x
  rw [localQ,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp [mul_smul,Complex.real_smul]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundTest
public import PlasmaLean.Design.CircularMovingNewtonMass
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Newtonian Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

variable {A : Space → Space →L[ℝ] ℝ} {J : Space → Space} {κ : ℝ}

theorem singular_int (c : Continuous A) (k : HasCompactSupport A) (m : Integrable J) :
    Integrable (fun z : Space × Space => ‖A z.1‖ * (‖J z.2‖ * (‖z.1-z.2‖^2)⁻¹))
      (volume.prod volume) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  have i := (((measurePreserving_prod_sub volume volume).comp
    Measure.measurePreserving_swap).integrable_comp_of_integrable
      (m.norm.mul_prod (part_int 1))).const_mul C
  have a := (c.integrable_of_hasCompactSupport (μ := volume) k).norm.mul_prod m.norm
  have y := m.aestronglyMeasurable.comp_snd (μ := (volume : Measure Space))
  refine (i.add a).mono' (((c.comp continuous_fst).norm.aestronglyMeasurable).mul
    (y.norm.mul ((by fun_prop : Measurable
      (fun z : Space × Space => (‖z.1-z.2‖^2)⁻¹)).aestronglyMeasurable))) ?_
  filter_upwards with z
  change ‖‖A z.1‖ * (‖J z.2‖ * (‖z.1-z.2‖^2)⁻¹)‖ ≤
    C * (‖J z.2‖ * part 1 (z.1-z.2)) + ‖A z.1‖ * ‖J z.2‖
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases d : z.1-z.2 ∈ ball (0:Space) (4*1)
  · rw [part,indicator_of_mem d]
    exact (mul_le_mul_of_nonneg_right (b _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [part,indicator_of_notMem d,mul_zero,mul_zero,zero_add]
  rw [mem_ball,dist_zero_right] at d
  have r : 1 ≤ ‖z.1-z.2‖^2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (inv_le_one_of_one_le₀ r)) (norm_nonneg _)

theorem pair_int (c : Continuous A) (k : HasCompactSupport A) (m : Integrable J)
    (S : Space →L[ℝ] Space →L[ℝ] Space) :
    Integrable (fun z : Space × Space => A z.1 (S (J z.2) (inverseCube (z.1-z.2))))
      (volume.prod volume) := by
  have y := m.aestronglyMeasurable.comp_snd (μ := (volume : Measure Space))
  have d : Measurable (fun z : Space × Space => inverseCube (z.1-z.2)) := by
    unfold inverseCube; fun_prop
  have v : Continuous (fun z : Space × Space × Space => A z.1 (S z.2.1 z.2.2)) := by fun_prop
  refine ((singular_int c k m).const_mul ‖S‖).mono'
    (v.comp_aestronglyMeasurable (continuous_fst.aestronglyMeasurable.prodMk
      (y.prodMk d.aestronglyMeasurable))) ?_
  filter_upwards with z
  have eq : ‖inverseCube (z.1-z.2)‖ = (‖z.1-z.2‖^2)⁻¹ := by
    rw [inverseCube,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖z.1-z.2‖^3)⁻¹)]
    by_cases h : ‖z.1-z.2‖ = 0
    · simp [h]
    field_simp
  refine ((A z.1).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (((S (J z.2)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (S.le_opNorm _) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
  rw [eq];ring

theorem raw_pair (c : Continuous A) (k : HasCompactSupport A) (b : BoundedWinding κ J) :
    Integrable (fun x => A x (volumeField κ J x)) ∧
    (∫ x, A x (volumeField κ J x)) = κ/(4*Real.pi) *
      ∫ y, ∫ x, A x (cross (J y) (inverseCube (x-y))) := by
  have i := pair_int c k b.integrable crossBilinear
  have eq (x : Space) : A x (volumeField κ J x) = κ/(4*Real.pi) *
      ∫ y, A x (cross (J y) (inverseCube (x-y))) := by
    rw [volumeField,map_smul,smul_eq_mul,← (A x).integral_comp_comm (b.kernel x)]
    simp only [currentKernel,inverseCube,← crossBilinear_apply,map_smul]
  simp_rw [eq]
  exact ⟨i.integral_prod_left.const_mul _,by rw [integral_const_mul,integral_integral_swap i]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground

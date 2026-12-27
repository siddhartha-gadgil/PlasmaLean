/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAdmissible

/-! # Quadratic laws for the constituent terms of the ideal variation -/

@[expose] public section
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Load

variable {D : Set Space} {F G : Space → Space} {J h k : Label}

/-- Parallelogram law for the integrals of squared field norms. -/
theorem energy_parallelogram (f : MemLp F 2 (volume.restrict D))
    (g : MemLp G 2 (volume.restrict D)) :
    energy D (F+G) + energy D (F-G) = 2 * (energy D F + energy D G) := by
  have i {Y : Space → Space} (m : MemLp Y 2 (volume.restrict D)) :=
    (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  unfold energy
  rw [← integral_add (i (f.add g)) (i (f.sub g)), ← integral_add (i f) (i g),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => parallelogram_law_with_norm ℝ (F x) (G x))

theorem energy_smul (c : ℝ) (F : Space → Space) (D : Set Space) :
    energy D (c • F) = c^2 * energy D F := by
  simp only [energy,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul]

theorem potential_parallelogram (cj : Continuous J) (ch : Continuous h) (ck : Continuous k) :
    potential J (h+k) + potential J (h-k) = 2 * (potential J h + potential J k) := by
  have i {a : Label} (ca : Continuous a) := cell_integrable (cj.mul (ca.pow 2))
  unfold potential
  erw [← integral_add (i (ch.add ck)) (i (ch.sub ck)), ← integral_add (i ch) (i ck),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem potential_smul (c : ℝ) (J h : Label) :
    potential J (c • h) = c^2 * potential J h := by
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

private theorem div_square {K : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (cf : ContDiff ℝ 1 F) : IntegrableOn (fun x => fieldDiv F x ^ 2) D := by
  have d := cf.continuous_fderiv one_ne_zero
  have c : Continuous (fieldDiv F) := by
    unfold fieldDiv divOp
    fun_prop
  exact ((c.pow 2).continuousOn.integrableOn_compact cp).mono_set sub

/-- Compressional energy on any subset of a compact region. -/
theorem div_parallelogram {K : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (cf : ContDiff ℝ 1 F) (cg : ContDiff ℝ 1 G) :
    (∫ x in D, fieldDiv (F+G) x ^ 2) + (∫ x in D, fieldDiv (F-G) x ^ 2) =
      2 * ((∫ x in D, fieldDiv F x ^ 2) + (∫ x in D, fieldDiv G x ^ 2)) := by
  rw [← integral_add (div_square (F := F+G) cp sub (cf.add cg)) (div_square (F := F-G) cp sub (cf.sub cg)),
    ← integral_add (div_square cp sub cf) (div_square cp sub cg), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have f := cf.differentiable one_ne_zero x
  have g := cg.differentiable one_ne_zero x
  simp [fieldDiv,fderiv_add f g,fderiv_sub f g,divOp,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem div_smul (c : ℝ) (cf : ContDiff ℝ 1 F) (D : Set Space) :
    (∫ x in D, fieldDiv (c • F) x ^ 2) = c^2 * (∫ x in D, fieldDiv F x ^ 2) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [fieldDiv,fderiv_const_smul (cf.differentiable one_ne_zero x),divOp,
    ← Finset.mul_sum,mul_pow]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow

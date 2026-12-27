/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEnergyLaw

/-! # Real cross coefficients of the magnetic, compressional and surface terms -/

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


private theorem integral_cross {X : Type} [MeasurableSpace X] {ν : Measure X}
    (a : ℝ) {r s t u : X → ℝ} (ir : Integrable r ν) (is : Integrable s ν)
    (it : Integrable t ν)
    (eq : ∀ x, u x = a^2*r x + s x + a*(t x - r x - s x)) :
    (∫ x, u x ∂ν) = a^2*(∫ x, r x ∂ν) + (∫ x, s x ∂ν) +
      a*((∫ x, t x ∂ν) - (∫ x, r x ∂ν) - (∫ x, s x ∂ν)) := by
  erw [← integral_sub it ir, ← integral_sub (it.sub ir) is, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (ir.const_mul _) is]
  erw [← integral_add ((ir.const_mul (a^2)).add is) (((it.sub ir).sub is).const_mul a)]
  exact integral_congr_ae (Eventually.of_forall eq)

theorem energy_cross (a : ℝ) (f : MemLp F 2 (volume.restrict D))
    (g : MemLp G 2 (volume.restrict D)) :
    energy D (a • F+G) = a^2*energy D F + energy D G +
      a*(energy D (F+G) - energy D F - energy D G) := by
  have i {Y : Space → Space} (m : MemLp Y 2 (volume.restrict D)) :=
    (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  apply integral_cross a (i f) (i g) (i (f.add g))
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,sq_abs,mul_pow]
  ring

theorem potential_cross (a : ℝ) (cj : Continuous J) (ch : Continuous h) (ck : Continuous k) :
    potential J (a • h+k) = a^2*potential J h + potential J k +
      a*(potential J (h+k) - potential J h - potential J k) := by
  have i {b : Label} (c : Continuous b) :
      Integrable (fun q => J q * b q ^ 2) cellMeasure := cell_integrable (cj.mul (c.pow 2))
  apply integral_cross a (i ch) (i ck) (i (b := h+k) (ch.add ck))
  intro x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring
private theorem div_square {K : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (cf : ContDiff ℝ 1 F) : IntegrableOn (fun x => fieldDiv F x ^ 2) D := by
  have d := cf.continuous_fderiv one_ne_zero
  have c : Continuous (fieldDiv F) := by
    unfold fieldDiv divOp
    fun_prop
  exact ((c.pow 2).continuousOn.integrableOn_compact cp).mono_set sub

theorem div_cross (a : ℝ) {K : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (cf : ContDiff ℝ 1 F) (cg : ContDiff ℝ 1 G) :
    (∫ x in D, fieldDiv (a • F+G) x ^ 2) =
      a^2*(∫ x in D, fieldDiv F x ^ 2) + (∫ x in D, fieldDiv G x ^ 2) +
      a*((∫ x in D, fieldDiv (F+G) x ^ 2) - (∫ x in D, fieldDiv F x ^ 2) -
        (∫ x in D, fieldDiv G x ^ 2)) := by
  apply integral_cross a (div_square cp sub cf) (div_square cp sub cg)
    (div_square (F := F+G) cp sub (cf.add cg))
  intro x
  have f := cf.differentiable one_ne_zero x
  have g := cg.differentiable one_ne_zero x
  have af : DifferentiableAt ℝ (a • F) x := f.const_smul a
  simp [fieldDiv,fderiv_add f g,fderiv_add af g,fderiv_const_smul f,divOp,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow

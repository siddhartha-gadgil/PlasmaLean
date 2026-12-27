/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilReduction
public import PlasmaLean.Design.CircularMovingGraphPulseGrowth
public import PlasmaLean.Design.CircularMovingGraphJumpDilation

/-! # Dilation of the bulk terms of the ideal energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}

def back (L : ℝ) (x : Space) := L⁻¹ • x

theorem pull_volume (pl : 0 < L) {D : Set Space} (md : MeasurableSet D)
    (f : Space → ℝ) :
    (∫ x in back L ⁻¹' D, f (back L x)) = L^3 * ∫ x in D, f x := by
  have m : Measurable (back L) := by unfold back; fun_prop
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [← integral_indicator (md.preimage m),← integral_indicator md]
  have e : (back L ⁻¹' D).indicator (fun x => f (back L x)) =
      fun x => D.indicator f (L⁻¹ • x) := by
    funext x
    by_cases h : back L x ∈ D <;> simp [← show back L x = L⁻¹ • x from rfl,mem_preimage,h]
  rw [e,Measure.integral_comp_inv_smul_of_nonneg volume (D.indicator f) pl.le,h3,smul_eq_mul]

theorem mass (pl : 0 < L) {D : Set Space} (md : MeasurableSet D) (V : Space → Space) :
    Load.energy (back L ⁻¹' D) (V ∘ back L) = L^3 * Load.energy D V :=
  pull_volume pl md (fun x => ‖V x‖^2)

theorem energy (pl : 0 < L) {D : Set Space} (md : MeasurableSet D) (Z : Space → Space) :
    Load.energy (back L ⁻¹' D) (L⁻¹ • (Z ∘ back L)) = L * Load.energy D Z := by
  unfold Load.energy
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pl).le,mul_pow]
  rw [integral_const_mul]
  change L⁻¹ ^ 2 * Load.energy _ (Z ∘ back L) = _
  rw [mass pl md]
  unfold Load.energy
  field_simp

theorem curl (L : ℝ) (V B : Space → Space) :
    frozen (V ∘ back L) (B ∘ back L) = L⁻¹ • (frozen V B ∘ back L) := by
  funext x
  let f := fun y => cross (V y) (B y)
  change curlOp (fderiv ℝ (fun y => f (L⁻¹ • y)) x) = L⁻¹ • curlOp (fderiv ℝ f (L⁻¹ • x))
  rw [fderiv_comp_smul]
  ext i
  fin_cases i <;> simp [curlOp,mul_sub]

theorem div (L : ℝ) (V : Space → Space) (x : Space) :
    fieldDiv (V ∘ back L) x = L⁻¹ * fieldDiv V (back L x) := by
  change divOp (fderiv ℝ (fun y => V (L⁻¹ • y)) x) = _
  rw [fderiv_comp_smul]
  simp [fieldDiv,divOp,back,Finset.mul_sum]

theorem compression (pl : 0 < L) {D : Set Space} (md : MeasurableSet D) (V : Space → Space) :
    (∫ x in back L ⁻¹' D, fieldDiv (V ∘ back L) x ^ 2) =
      L * ∫ x in D, fieldDiv V x ^ 2 := by
  simp only [div,mul_pow]
  rw [integral_const_mul,pull_volume pl md (fun x => fieldDiv V x ^ 2)]
  field_simp

theorem potential (L : ℝ) (J h : Label) :
    Load.potential (L • J) h = L * Load.potential J h := by
  simp only [Load.potential,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakEquation
public import PlasmaLean.Design.CircularMovingGraphChargeSource
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Configuration-space form of the weak transport equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal






theorem velocity_split {β : ℝ} (pb : 0 < β) {p : Phase → ℝ}
    (mp : Measurable p) (bd : ∀ z, p z ∈ Icc (0:ℝ) 1)
    {g : Space → Space → ℝ} (mg : Measurable (Function.uncurry g))
    (op : IsOpen U) (fin : volume U ≠ ⊤) {C : ℝ}
    (bound : ∀ x v, ‖g x v‖ ≤ U.indicator (fun _ => |C| * (1 + ‖v‖)) x) :
    (∫ z, (1-p z) * g (loc z) (vel z) ∂ensemble (Liouville.weight β false)) =
    ∫ x, ∫ v, (1-p (Liouville.phase x v)) * g x v ∂velocityLaw β false := by
  have fp := (velocity_total pb false).1
  let _ : IsFiniteMeasure (velocityLaw β false) := ⟨lt_top_iff_ne_top.mpr fp⟩
  have mv : Integrable (fun v : Space => ‖v‖) (velocityLaw β false) := by
    refine ⟨by fun_prop,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [norm_norm]
    exact lt_top_iff_ne_top.mpr (velocity_first_finite pb false)
  have mu : Integrable (U.indicator (fun _ => |C|)) volume :=
    (integrable_indicator_iff op.measurableSet).mpr (integrableOn_const fin)
  have cm : Continuous (Function.uncurry Liouville.phase) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop
  let F := fun y : Space × Space => (1-p (Liouville.phase y.1 y.2)) * g y.1 y.2
  have m : Measurable F := (measurable_const.sub (mp.comp cm.measurable)).mul mg
  have i : Integrable F (volume.prod (velocityLaw β false)) := by
    refine (mu.mul_prod ((integrable_const (1:ℝ)).add mv)).mono' m.aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    have e := bd (Liouville.phase y.1 y.2)
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr e.2)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ e.1)).trans
    apply (bound _ _).trans
    simp [indicator]
  let E : Phase ≃ᵐ Space × Space := {
    toFun := fun z => (loc z,vel z)
    invFun := Function.uncurry Liouville.phase
    left_inv := phase_split
    right_inv := fun y => by simp [Function.uncurry,loc,vel]
    measurable_toFun := loc_cont.measurable.prodMk vel_cont.measurable
    measurable_invFun := cm.measurable }
  have e := (split_preserving false fp).integral_comp E.measurableEmbedding F
  rw [integral_prod _ i] at e
  simpa only [F,loc,vel,phase_split] using e

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow

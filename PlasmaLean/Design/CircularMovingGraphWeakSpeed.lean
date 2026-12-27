/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVariationTime
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # First speed moments over bounded launch regions -/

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





theorem speed_integrable {β : ℝ} (pb : 0 < β) (en : Bool)
    (op : IsOpen U) (fin : volume U ≠ ⊤) :
    Integrable ((loc ⁻¹' U).indicator (fun z => ‖vel z‖))
      (ensemble (Liouville.weight β en)) := by
  have fp := (velocity_total pb en).1
  let _ : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr fp⟩
  have mv : Integrable (fun v : Space => ‖v‖) (velocityLaw β en) := by
    refine ⟨by fun_prop,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [norm_norm]
    exact lt_top_iff_ne_top.mpr (velocity_first_finite pb en)
  have mu : Integrable (U.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff op.measurableSet).mpr (integrableOn_const fin)
  have m := (split_preserving en fp).integrable_comp_of_integrable (mu.mul_prod mv)
  refine m.congr (ae_of_all _ fun z => ?_)
  simp [indicator]

theorem vel_cont : Continuous vel := by
  unfold vel Liouville.velocity
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_apply _

def portion (φ : ℝ → Phase → Phase) (U : Set Space) (h : ℝ) (n : ℕ) (z : Phase) :=
  1 - turns φ U h n z

theorem portion_unit (f : ReversibleFlow k G φ) (U : Set Space) (h : ℝ) (n : ℕ)
    (z : Phase) : portion φ U h n z ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (turns_risk f U h n z).probability.2,
   sub_le_self _ (turns_risk f U h n z).probability.1⟩

theorem portion_measurable (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) : Measurable (portion φ U h n) := by
  have e : portion φ U h n = fun z =>
      ((fairFlip ∘ backwardLeg φ U h)^[n] (1 : Phase → ℝ≥0∞) z).toReal := by
    rw [← turns_survival f cg]
    funext z
    exact (ENNReal.toReal_ofReal (portion_unit f U h n z).1).symm
  rw [e]
  exact (f.measurable_backward_iterate op h n measurable_one).ennreal_toReal

theorem weak_change (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (U : Set Space) (h : ℝ) (n : ℕ) (t β : ℝ) (en : Bool) (g : Phase → ℝ) :
    (∫ z, (1 - deficit φ U h n t z) * g z ∂ensemble (Liouville.weight β en)) =
    ∫ z, portion φ U h n z * (if z ∈ survival φ U t then g (φ t z) else 0)
      ∂ensemble (Liouville.weight β en) := by
  let e : Phase ≃ᵐ Phase := {
    toFun := φ t
    invFun := φ (-t)
    left_inv := f.inverse t
    right_inv := fun x => by simpa using f.inverse (-t) x
    measurable_toFun := (f.joint.comp (continuous_const.prodMk continuous_id)).measurable
    measurable_invFun := (f.joint.comp (continuous_const.prodMk continuous_id)).measurable }
  rw [← (f.preserves t (measurable_weight β en)).integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have eq : φ t z ∈ clearLeg φ U t ↔ z ∈ survival φ U t := by
    have a := f.backward_survival (U := U) cg t (φ t z)
    rw [f.inverse] at a
    exact a.symm
  simp only [deficit,missed,eq,f.inverse,portion]
  split <;> simp

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow

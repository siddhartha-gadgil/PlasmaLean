/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovedShellEndpoints

/-! # Periodic primitive of continuous data with zero mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem zero_primitive {g : ℝ → ℝ} (cg : ContinuousOn g (Icc 0 (2*π)))
    (l : g 0 = 0) (r : g (2*π) = 0) (z : (∫ x in Icc 0 (2*π), g x) = 0) :
    ∃ u : ℝ → ℝ, Function.Periodic u (2*π) ∧ ContDiff ℝ 1 u ∧
      ∀ x ∈ Icc 0 (2*π), deriv u x = g x := by
  let _ : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  let G := fun x : ℝ => AddCircle.liftIco (2*π) 0 g x
  have c : Continuous G := (AddCircle.liftIco_zero_continuous (l.trans r.symm) cg).comp
    (by fun_prop : Continuous (fun x : ℝ => (x : AddCircle (2*π))))
  have per : Function.Periodic G (2*π) := by
    intro t
    simp only [G,AddCircle.coe_add_period]
  have e : EqOn G g (Icc 0 (2*π)) := by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · rw [h,show G (2*π) = G 0 by simpa using per 0,
        show G 0 = g 0 from AddCircle.liftIco_zero_coe_apply ⟨le_rfl,two_pi_pos⟩,l,r]
    exact AddCircle.liftIco_zero_coe_apply ⟨ht.1,h⟩
  have zero : (∫ x in (0:ℝ)..2*π, G x) = 0 := by
    rw [intervalIntegral.integral_of_le two_pi_pos.le,← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc e,z]
  let u := fun t => ∫ x in (0:ℝ)..t, G x
  have d (t : ℝ) : HasDerivAt u (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have du : deriv u = G := funext fun t => (d t).deriv
  refine ⟨u,?_,contDiff_one_iff_deriv.mpr ⟨?_,du.symm ▸ c⟩,fun x hx => by rw [du,e hx]⟩
  · intro t
    unfold u
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 t)
      (c.intervalIntegrable t (t+2*π)),per.intervalIntegral_add_eq t 0,zero_add,zero,add_zero]
  · exact fun t => (d t).differentiableAt

end PlasmaLean.Circular.Construction.Flow.Persist

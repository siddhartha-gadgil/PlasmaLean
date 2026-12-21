/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # Integration in a degree-one angular coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open MeasureTheory

theorem substitution {G H : ℝ → ℝ} (c : Continuous G) (p : Function.Periodic G (2*π))
    (h : ContDiff ℝ 1 H) (d : ∀ t, H (t+2*π) = H t + 2*π) :
    (∫ t in (0:ℝ)..2*π, G (H t) * deriv H t) = ∫ t in (0:ℝ)..2*π, G t := by
  trans ∫ u in H 0..H (2*π), G u
  · exact intervalIntegral.integral_comp_mul_deriv
      (fun x _ => (h.differentiable one_ne_zero x).hasDerivAt)
      (h.continuous_deriv le_rfl).continuousOn c
  · have e := d 0
    rw [zero_add] at e
    rw [e]
    simpa only [zero_add] using p.intervalIntegral_add_eq (H 0) 0

theorem graph_coord {H : ℝ → ℝ} (c : Continuous H)
    (d : ∀ t, H (t+2*π) = H t + 2*π) (m : StrictMono H) :
    ∃ K : ℝ ≃ₜ ℝ, (∀ t, K t = H t) ∧ ∀ t, K.symm (t+2*π) = K.symm t + 2*π := by
  let K := (m.orderIsoOfSurjective H (degree_one two_pi_pos c d)).toHomeomorph
  refine ⟨K,fun _ => rfl,fun t => K.injective ?_⟩
  have deg (u) : K (u+2*π) = K u + 2*π := d u
  rw [K.apply_symm_apply,deg,K.apply_symm_apply]

end PlasmaLean.Circular.Construction.Flow.Persist

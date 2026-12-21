/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDensityGerm

/-! # Vanishing of the primitive increment on the invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation

namespace InvariantGraph

variable {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)

theorem X_add (t : ℝ) : g.X (t+2*π) = g.X t + ((2*π,0) : Plane) := by
  simp [X, g.degree, g.periodic t, Prod.mk_add_mk]

theorem period_zero (B : Plane → ℝ) (per : Function.Periodic B ((2*π,0) : Plane))
    (cb : ∀ t, ContinuousAt B (g.X t)) (S : Plane → ℝ)
    (d : ∀ t, HasDerivAt (S ∘ g.X)
      (B (g.X (t+shift τ s r))*deriv g.H (t+shift τ s r) - B (g.X t)*deriv g.H t) t) :
    S (g.X 0 + ((2*π,0) : Plane)) = S (g.X 0) := by
  let f := fun t => B (g.X t) * deriv g.H t
  have cf : Continuous f :=
    (show Continuous (B ∘ g.X) from continuous_iff_continuousAt.mpr fun t =>
      (cb t).comp g.smooth.continuous.continuousAt).mul
      (g.bounds.1.1.continuous_deriv (by norm_num))
  have pf : Function.Periodic f (2*π) := by
    intro t
    unfold f
    rw [g.X_add, per _, ← deriv_comp_add_const,
      show (fun u => g.H (u+2*π)) = fun u => g.H u + 2*π from funext g.degree,
      deriv_add_const]
  let Ω := shift τ s r
  have cs : Continuous (fun t => f (t+Ω)) := cf.comp (continuous_id.add continuous_const)
  have eq : (∫ t in (0:ℝ)..2*π, f (t+Ω) - f t) = (S ∘ g.X) (2*π) - (S ∘ g.X) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((cs.sub cf).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cs.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, zero_add, add_comm (2*π) Ω,
    pf.intervalIntegral_add_eq Ω 0, zero_add, sub_self] at eq
  rw [← g.X_add, zero_add]
  exact sub_eq_zero.mp eq.symm

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGraphPropagation
public import PlasmaLean.Design.CircularMeanTwist
public import PlasmaLean.Design.CircularGoodDivisors

/-! # Nonzero mean shear in the graph frame for any positive continuous density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace InvariantGraph

variable {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)

def shear (ρ : ℝ → ℝ) (t : ℝ) :=
  deriv (fun u => (twistStep τ s E ((g.X t).1,u)).1) (g.X t).2 /
    (ρ t * deriv g.H t * deriv g.H (t+shift τ s r))

theorem mean_shear (h : CircleInput τ s r E)
    (ρ : ℝ → ℝ) (c : Continuous ρ) (pos : ∀ t, 0 < ρ t) :
    (∫ t in (0:ℝ)..2*π, g.shear ρ t) ≠ 0 := by
  have cd : Continuous (deriv g.H) := g.bounds.1.1.continuous_deriv (by norm_num)
  have dp (t : ℝ) : 0 < deriv g.H t := lt_of_lt_of_le (by norm_num) (g.slope t).1
  obtain ⟨ht,hs,hf,sm,_⟩ := h
  exact mean_twist_ne_zero ht hs sm g.X g.smooth.continuous (g.interior hf)
    (fun t => ρ t * deriv g.H t * deriv g.H (t+shift τ s r))
    ((c.mul cd).mul (cd.comp (continuous_id.add continuous_const)))
    (fun t => mul_pos (mul_pos (pos t) (dp t)) (dp _))

def Regular (g : InvariantGraph τ s r E) :=
  ContDiff ℝ 17 g.X ∧
  (∀ t, (g.X t).2 ∈ Icc (3/2:ℝ) (9/2)) ∧
  (∀ t, deriv g.H t ∈ Icc (1/2:ℝ) (3/2)) ∧
  (∃ γ : ℝ, 0 < γ ∧ ∀ k : ℤ, k ≠ 0 → ∀ m : ℤ,
    γ ≤ |(k:ℝ)|^2 * |(k:ℝ)*(shift τ s r/(2*π)) - m|) ∧
  ∀ ρ : ℝ → ℝ, Continuous ρ → (∀ t, 0 < ρ t) →
    (∫ t in (0:ℝ)..2*π, g.shear ρ t) ≠ 0

theorem regular (h : CircleInput τ s r E) : g.Regular :=
  ⟨g.smooth,g.action h.2.2.1,g.slope,good_divisors h.1 h.2.1 h.2.2.1,g.mean_shear h⟩

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceExtra

/-! # A price independent of the magnetic field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

theorem excess_cost {p : ℝ} (u : 0 < r) (l : 0 < ℓ) (a : 0 < t)
    (e : 5*p/2 ≤ Real.sqrt t * (ℓ*r)) :
    5/(8*r^2) * (4*r*(p/(t*ℓ))) ≤ (Real.sqrt t)⁻¹ := by
  have g := Real.sqrt_pos.mpr a
  rw [show 5/(8*r^2) * (4*r*(p/(t*ℓ))) =
      (5*p/2)/(Real.sqrt t * (ℓ*r)) * (Real.sqrt t)⁻¹ from by
    field_simp
    rw [Real.sq_sqrt a.le]
    ring]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr e)

theorem charged_bill {x d z g w p : ℝ} (u : 0 < r) (l : 0 < ℓ) (a : 0 < t)
    (e : 5*p/2 ≤ Real.sqrt t * (ℓ*r)) (j : 0 ≤ w)
    (q : |x| ≤ 2*r) (h : |d| ≤ r/10) (b : g ∈ Icc 0 (r^2/32))
    (k : |z| ≤ p/(t*ℓ) * w) :
    5/(8*r^2) * max (-(2*x*(d+z) + 2*g)) 0 + 2/(3*(r^2)^2) * |4*x^2*g| ≤
      1 + (Real.sqrt t)⁻¹ * w := by
  have m : -(2*x*z) ≤ 4*r*(p/(t*ℓ))*w := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)),mul_assoc (4*r)]
    exact mul_le_mul (by linarith only [q]) k (abs_nonneg _) (by positivity)
  have n : max (-(2*x*(d+z) + 2*g)) 0 ≤ max (-(2*x*d + 2*g)) 0 + 4*r*(p/(t*ℓ))*w := by
    apply max_le
    · linarith only [m,le_max_left (-(2*x*d + 2*g)) (0:ℝ)]
    have a' : 0 ≤ p/(t*ℓ)*w := (abs_nonneg _).trans k
    rw [mul_assoc (4*r)]
    exact add_nonneg (le_max_right _ _) (by positivity)
  have f := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ 5/(8*r^2))
  have g₀ := mul_le_mul_of_nonneg_right (excess_cost u l a e) j
  linarith only [bill u q h b, f, g₀]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistReversed
public import PlasmaLean.Design.CircularPersistDistortion

/-! # A one turn bound fixing the integer in the angular lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem offset_near (d : SectionWitness F R z ι) (close : |x-ι| < 1/4) :
    |offset d x - d.Ω| < π/2 := by
  have e : (d.k : ℝ) - ι = d.Ω / (2*π) := by linarith [d.label]
  have eq : offset d x - d.Ω = -(2*π)*(x-ι) := by
    unfold offset
    linear_combination -(div_eq_iff two_pi_pos.ne').mp e.symm
  rw [eq,abs_mul,abs_neg,abs_of_pos two_pi_pos]
  linarith [mul_lt_mul_of_pos_left close two_pi_pos]

theorem lift_bound (d : SectionWitness F R z ι) (close : |x-ι| < 1/4)
    {τ s m : ℝ} {E : Plane → Plane} (j : InvariantGraph τ s m E)
    (step : ∀ u, d.chart.R (j.X u) = j.X (u+d.Ω))
    {u : ℝ} {y : Plane} (near : dist y (d.chart.R (j.X u)) < 1) :
    |y.1 - j.H u - offset d x| < 2*π := by
  rw [step,Prod.dist_eq] at near
  have one : |y.1 - j.H (u+d.Ω)| < 1 := by
    rw [← Real.dist_eq]
    exact (max_lt_iff.mp near).1
  obtain ⟨a,b⟩ := abs_lt.mp one
  obtain ⟨c,e⟩ := abs_le.mp (distortion j u d.Ω)
  obtain ⟨f,k⟩ := abs_lt.mp (offset_near d close)
  rw [abs_lt]
  constructor <;> linarith [Real.pi_gt_three]

end Persist

end PlasmaLean.Circular.Construction.Flow

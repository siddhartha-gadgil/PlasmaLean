/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorWall

/-! # An independent obstruction in the first separated winding band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open KAMCost

variable {q : Plan} {p : Setup q} {x u L : ℝ}

/-- At the center of the pressure disk a balanced initial label has
exactly the seed frequency. The frequency shift is itself a residual. -/
theorem drift (h : p.Initial x) : |x-p.a| ≤ q.e := by
  let y := (p.seed 0).state 0
  have hz := (KAMCost.center p).2.1
  have ht := (KAMCost.center p).1
  have zero := (p.balanced _ hz).le
  have b := h _ ht _ hz
  simp only [Setup.defect,errorSize,max_le_iff] at zero b
  have z : JetData.winding p.a (p.V 0 0) y = 0 :=
    norm_eq_zero.mp (le_antisymm zero.2.1 (norm_nonneg _))
  have eq : JetData.winding x (p.V 0 0) y = -((x:ℂ)-p.a) := by
    unfold JetData.winding at z ⊢
    rw [show y.2.2.1 = 1 from p.J _ ht _ hz] at z ⊢
    linear_combination z
  have c : ‖JetData.winding x (p.V 0 0) y‖ ≤ q.e := b.2.1
  rwa [eq,norm_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at c

/-- Calibration of a positive first jump at ten percent of total
pressure. The marker u² is the frequency scale of the separated band. -/
theorem launch (w : Newton.Allowed q x) (tube : p.Tube x) (h : p.Initial x)
    (band : u^2 < |x-p.a|) (pl : 0 < L) (pu : 0 < u) (jump : L^2*u^3 = 3.2) :
    1.5e13 < L := by
  have v : u < 2.4e-9 := by
    by_contra! b
    linarith only [pow_le_pow_left₀ (by norm_num) b 2,band,drift h,
      launch_cap (rate_floor tube w)]
  by_contra! l
  linarith only [jump,mul_le_mul (pow_le_pow_left₀ pl.le l 2) (pow_le_pow_left₀ pu.le v.le 3)
    (by positivity) (by positivity)]

/-- The specific comparison used by the controlled-graph route pays
half the initial budget for the winding change. -/
theorem controlled (w : Newton.Allowed q x) (tube : p.Tube x)
    {α : ℝ} (ha : α ≤ 1) (near : |x-p.a| ≤ α*q.e/2)
    (band : u^2 < |x-p.a|) (pl : 0 < L) (pu : 0 < u) (jump : L^2*u^3 = 3.2) :
    2.5e13 < L := by
  have e : 0 ≤ q.e := q.run.initial ▸ q.run.budget.hn 0
  have v : u < 1.7e-9 := by
    by_contra! b
    linarith only [pow_le_pow_left₀ (by norm_num) b 2,band,near,
      launch_cap (rate_floor tube w),mul_le_mul_of_nonneg_right ha e]
  by_contra! l
  linarith only [jump,mul_le_mul (pow_le_pow_left₀ pl.le l 2) (pow_le_pow_left₀ pu.le v.le 3)
    (by positivity) (by positivity)]


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetBoost

/-! # The exponential startup pulse has a small integrated cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


/-- An exact decaying-power integral. No bound on the duration of
the discharge is needed. -/
theorem exponential_cost {d t A : ℝ} (pd : 0 < d) (pa : 0 ≤ A) :
    (∫ s in (0:ℝ)..t, A * Real.exp (-(d*s))) ≤ A/d := by
  let f := fun s : ℝ => -(A/d) * Real.exp (-(d*s))
  have e (s : ℝ) : HasDerivAt f (A * Real.exp (-(d*s))) s := by
    convert ((((hasDerivAt_id' s).const_mul d).neg.exp).const_mul (-(A/d))) using 1
    simp only [Pi.neg_apply]
    field_simp
  have k : Continuous (fun s => A * Real.exp (-(d*s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)
    (fun s _ => e s) (k.intervalIntegrable _ _)]
  simp only [f,mul_zero,neg_zero,Real.exp_zero,mul_one]
  linarith only [mul_nonneg (div_nonneg pa pd.le) (Real.exp_pos (-(d*t))).le]

namespace Medium

variable (m : Medium)

def energyBoost (b t : ℝ) (z : Space) :=
  ∫ s in (0:ℝ)..t, m.boost b s z

theorem boost_time (b : ℝ) (z : Space) : Continuous (fun s => m.boost b s z) :=
  (m.continuous_boost b).comp (continuous_id.prodMk continuous_const)

theorem energy_continuous (b : ℝ) : Continuous (Function.uncurry (m.energyBoost b)) := by
  have e : Continuous (fun y : (ℝ × Space) × ℝ => (y.2,y.1.2)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) (f:=fun y : ℝ × Space => fun s => m.boost b s y.2)
    ((m.continuous_boost b).comp e) continuous_fst

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

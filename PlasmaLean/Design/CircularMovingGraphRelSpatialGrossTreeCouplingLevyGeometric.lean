/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyResponse

/-! # Control of Euler accumulation by an undamped remainder sum -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def step (v w : I) (c : ℝ) (n : ℕ) := 1-c*meshWidth v w n/2

theorem step_small (e : v ≤ w) (a : 0 ≤ c) :
    ∀ᶠ n in atTop, ‖(step v w c n:ℂ)‖ ≤ 1 := by
  have r := ((width_limit v w).const_mul c).div_const 2
  rw [mul_zero,zero_div] at r
  filter_upwards [r.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n h
  rw [Complex.norm_real,Real.norm_eq_abs,step,abs_of_nonneg (sub_nonneg.mpr h.le)]
  exact sub_le_self _ (div_nonneg (mul_nonneg a (width_nonnegative e _)) (by norm_num))

theorem step_limit (v w : I) (c : ℝ) :
    Tendsto (fun n => (step v w c n:ℂ)^(n+1)) atTop
      (𝓝 (↑(Real.exp (-(c * (w.val-v.val))/2)):ℂ)) := by
  have d := (Real.tendsto_one_add_div_pow_exp (-(c * (w.val-v.val))/2)).comp
    (tendsto_add_atTop_nat 1)
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp d).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Complex.ofReal_pow]
  congr 2
  unfold step meshWidth
  ring

theorem geometric_bound {n : ℕ} {q : ℂ} {u : ℕ → ℂ} {d : ℕ → ℝ}
    (a : ‖q‖ ≤ 1) (h : ∀ j < n, ‖u (j+1)-q*u j‖ ≤ d j) :
    ‖u n - q^n * u 0‖ ≤ ∑ j ∈ Finset.range n, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r := ih (fun j k => h _ (Nat.lt_succ_of_lt k))
    have z : u (n+1) - q^(n+1) * u 0 =
        q * (u n - q^n * u 0) + (u (n+1)-q*u n) := by rw [pow_succ]; ring
    rw [Finset.sum_range_succ,z]
    apply le_trans (norm_add_le ..)
    apply add_le_add _ (h _ (Nat.lt_succ_self n))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a).trans r

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

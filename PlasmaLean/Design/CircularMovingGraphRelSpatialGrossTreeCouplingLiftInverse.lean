/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoRecord

/-! # Continuous inverse coefficients for the inverse-cubic angular noise -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

/-- For the inverse-cubic rate the inverse angular matrix has a
continuous zero extension at zero momentum, even though the original
noise coefficient may diverge toward that point. -/
def inverseColumn (κ : ℝ) (l j : Fin 3) (q : Space) :=
  axisVelocity l q j / (Real.sqrt (2*κ) * Real.sqrt ‖q‖)

theorem inverse_norm (κ : ℝ) (l j : Fin 3) (q : Space) :
    ‖inverseColumn κ l j q‖ ≤ Real.sqrt ‖q‖ / Real.sqrt (2*κ) := by
  have a : ‖axisVelocity l q j‖ ≤ ‖q‖ :=
    (PiLp.norm_apply_le (axisVelocity l q) j).trans
      (Rel.Mild.Column.Change.axisVelocity_le q l)
  rw [inverseColumn,norm_div,Real.norm_of_nonneg
    (show 0 ≤ Real.sqrt (2*κ) * Real.sqrt ‖q‖ by positivity)]
  apply le_trans (div_le_div_of_nonneg_right a (by positivity))
  rw [mul_comm,← div_div,Real.div_sqrt]

theorem inverse_continuous (κ : ℝ) (l j : Fin 3) :
    Continuous (inverseColumn κ l j) := by
  by_cases b : 0 < 2*κ
  · apply continuous_iff_continuousAt.mpr
    intro q
    by_cases v : q = 0
    · subst q
      have h : inverseColumn κ l j 0 = 0 := by simp [inverseColumn]
      rw [ContinuousAt,h]
      apply squeeze_zero_norm (inverse_norm κ l j)
      simpa [ContinuousAt] using ((continuous_norm.continuousAt (x:=(0:Space))).sqrt
        |>.div_const (Real.sqrt (2*κ)))
    have a := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp
      (Rel.Mild.Column.Change.axisVelocity_smooth (n:=1) l).continuous
    exact a.continuousAt.div (continuousAt_const.mul continuous_norm.continuousAt.sqrt)
      (mul_ne_zero (Real.sqrt_pos.mpr b).ne' (Real.sqrt_pos.mpr (norm_pos_iff.mpr v)).ne')
  unfold inverseColumn
  simp only [Real.sqrt_eq_zero_of_nonpos (not_lt.mp b),zero_mul,div_zero]
  exact continuous_const

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

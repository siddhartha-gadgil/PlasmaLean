/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructIntegral

/-! # Continuous truncations of the inverse-cubic angular matrix -/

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

open Stochastic

/-- Clip the angular frequency factor before multiplying by the
infinitesimal rotation. The result is continuous even at zero. -/
def clippedSigma (κ : ℝ) (n : ℕ) (j l : Fin 3) (q : Space) :=
  min (n:ℝ) (Real.sqrt (2 * (κ / ‖q‖^3))) * axisVelocity l q j

theorem clipped_bound (κ : ℝ) (n : ℕ) (j l : Fin 3) (q : Space) :
    ‖clippedSigma κ n j l q‖ ≤ (n:ℝ) * ‖q‖ := by
  have e : 0 ≤ min (n:ℝ) (Real.sqrt (2 * (κ / ‖q‖^3))) := by positivity
  rw [clippedSigma,norm_mul,Real.norm_of_nonneg e]
  exact mul_le_mul (min_le_left _ _) ((PiLp.norm_apply_le (axisVelocity l q) j).trans
    (Rel.Mild.Column.Change.axisVelocity_le q l)) (norm_nonneg _) (by positivity)

theorem clipped_continuous (κ : ℝ) (n : ℕ) (j l : Fin 3) :
    Continuous (clippedSigma κ n j l) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases h : q = 0
  · subst q
    have e : clippedSigma κ n j l 0 = 0 :=
      norm_le_zero_iff.mp (by simpa using clipped_bound κ n j l 0)
    rw [ContinuousAt,e]
    apply squeeze_zero_norm (clipped_bound κ n j l)
    simpa using (continuous_norm.continuousAt (x:=(0:Space))).tendsto.const_mul (n:ℝ)
  have m := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp
    (Rel.Mild.Column.Change.axisVelocity_smooth (n:=1) l).continuous
  exact (continuousAt_const.min (continuousAt_const.mul
    (continuousAt_const.div (continuous_norm.continuousAt.pow 3)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr h)))).sqrt).mul m.continuousAt

theorem clipped_eventually (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (j l : Fin 3) (x : State) :
    ∀ᶠ n in atTop, clippedSigma κ n j l x.2.2 = sigma y i j l x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.sqrt (2 * (κ / ‖x.2.2‖^3))))] with n h
  rw [sigma,frequency,d,clippedSigma,min_eq_right h]

theorem clipped_error (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (n : ℕ) (j l : Fin 3) (x : State) :
    ‖clippedSigma κ n j l x.2.2 - sigma y i j l x‖ ≤ ‖sigma y i j l x‖ := by
  rw [sigma,frequency,d,clippedSigma,← sub_mul,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)),
    abs_of_nonneg (Real.sqrt_nonneg _),neg_sub]
  exact sub_le_self _ (by positivity)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

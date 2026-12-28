/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsVariance

/-! # Variance loss no greater than squared velocity radius times mass -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}

theorem second_strict (k : Law ρ J L) (p : 0 < ρ z.1 z.2) :
    Action.kinetic ρ J z.1 z.2 < second L z := by
  refine (second_bound k z).lt_of_ne ?_
  intro e
  have q := pythagoras k z (bulk ρ J z)
  simp only [e,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero] at q
  have u := k.spread p (bulk ρ J z)
  simp_rw [norm_sub_rev _ (bulk ρ J z)] at u
  rw [conditional,integral_smul_measure,q,smul_zero] at u
  exact lt_irrefl _ u

theorem second_close (k : Law ρ J L) (z : ℝ × Space)
    (a : ∀ᵐ m ∂conditional L z, ‖transportVelocity m-v‖ ≤ δ) :
    second L z ≤ Action.kinetic ρ J z.1 z.2 + δ^2 * ρ z.1 z.2 := by
  let := k.finite z
  have m : ∀ᵐ u ∂L z, ‖transportVelocity u-v‖ ≤ δ := by
    rw [ae_iff,conditional,smul_apply,smul_eq_mul,mul_eq_zero] at a
    exact ae_iff.mpr (a.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))
  have u := integral_mono_of_nonneg (ae_of_all (L z) (fun t =>
    sq_nonneg ‖v-transportVelocity t‖)) (integrable_const (δ^2))
    (m.mono (fun t h => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_rev _ _).trans_le h) 2))
  rw [pythagoras k,integral_const,k.mass,smul_eq_mul,mul_comm (ρ z.1 z.2)] at u
  have n := mul_nonneg (sq_nonneg ‖v-bulk ρ J z‖) (causal_mass (law_causal k z))
  linarith only [u,n]

def contribution (y : SI.System W) (i : Fin 4) (w : Space → ℝ) :=
  Action.kinetic ((y.u i).moment w) (flow y i w)

theorem Around.gap (k : Around i w v δ) (y : SI.System W)
    (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) (z : ℝ × Space) :
    second (cloud y i w) z ≤ contribution y i w z.1 z.2 + δ^2 * (y.u i).moment w z.1 z.2 :=
  second_close (weighted_law y i a n) z (k.sector y a z)

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

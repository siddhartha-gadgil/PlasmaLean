/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneOffset

/-! # One-dimensional primitives for the charge per unit offset -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Offset

variable {g f : ℝ → ℝ} {a b w : ℝ}


def tail (g : ℝ → ℝ) (s : ℝ) := -(∫ x in Ici s, g x)

theorem tail_difference (ig : Integrable g) (a b : ℝ) :
    tail g b - tail g a = ∫ x in a..b, g x := by
  simp only [tail,integral_Ici_eq_integral_Ioi]
  rcases le_total a b with p|p
  · rw [← intervalIntegral.integral_Ioi_sub_Ioi ig.integrableOn p]
    ring
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_Ioi_sub_Ioi ig.integrableOn p]
  ring

theorem tail_continuous (ig : Integrable g) : Continuous (tail g) := by
  have e : tail g = fun b => (∫ x in (0:ℝ)..b, g x) + tail g 0 :=
    funext fun b => sub_eq_iff_eq_add.mp (tail_difference ig 0 b)
  rw [e]
  exact (ig.continuous_primitive 0).add continuous_const

theorem tail_derivative (ig : Integrable g) (cf : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) :
    (∫ x, deriv f x * tail g x) = -∫ x, f x * g x := by
  have i : Integrable (deriv f) :=
    (cf.continuous_deriv (by simp)).integrable_of_hasCompactSupport cp.deriv
  let H := fun x y => if x ≤ y then deriv f x * g y else 0
  have j : Integrable (Function.uncurry H) (volume.prod volume) := by
    have m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    refine ((i.mul_prod ig).indicator m).congr (Eventually.of_forall fun z => ?_)
    simp [Set.indicator_apply,Function.uncurry,H]
  have e (x : ℝ) : (∫ y, H x y) = -(deriv f x * tail g x) := by
    rw [show H x = (Ici x).indicator (fun y => deriv f x * g y) by rfl,
      integral_indicator measurableSet_Ici,integral_const_mul,tail,mul_neg,neg_neg]
  have p (y : ℝ) : (∫ x, H x y) = f y * g y := by
    rw [show (fun x => H x y) = (Iic y).indicator (fun x => deriv f x * g y) by rfl,
      integral_indicator measurableSet_Iic,integral_mul_const,cp.integral_Iic_deriv_eq
        (cf.of_le (by simp))]
  have b := integral_integral_swap j
  simp only [e,p,integral_neg] at b
  linarith only [b]

end Offset

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

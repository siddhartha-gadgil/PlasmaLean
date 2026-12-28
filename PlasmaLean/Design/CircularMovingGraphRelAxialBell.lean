/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialBeam

/-! # Comparison of a fourth-order meridional weight with radial kernels -/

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


def bell (x : Space) : ℝ := ((1+‖x‖^2)^2)⁻¹

theorem bell_nonneg (x : Space) : 0 ≤ bell x := by unfold bell; positivity

theorem bell_integrable : Integrable bell := by
  have h : (Module.finrank ℝ Space : ℝ) < 4 := by norm_num [Space]
  have k := integrable_rpow_neg_one_add_norm_sq (μ:=volume) h
  rw [show (-(4:ℝ) / 2) = -((2:ℕ):ℝ) by norm_num] at k
  refine k.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2),Real.rpow_natCast,bell]

def bellCost (C : ℝ) := 1 + 2*C^2*(1+(40*SI.light)^2)

private theorem widen (x w : ℝ) (p : 0 < w) :
    1+x^2 ≤ (1+w^2)*(1+(x/w)^2) := by
  have m : w^2 * (x/w)^2 = x^2 := by field_simp
  nlinarith only [m,sq_nonneg w,sq_nonneg (x/w)]

private theorem decay {C r x w : ℝ} (p : 0 < w) (u : 0 ≤ r)
    (h : r ≤ C * (1+|x|)) : 1+r^2 ≤ (1+2*C^2*(1+w^2))*(1+(x/w)^2) := by
  have a : (1+|x|)^2 ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have b := pow_le_pow_left₀ u h 2
  rw [mul_pow] at b
  have l := b.trans (mul_le_mul_of_nonneg_left a (sq_nonneg C))
  have g := mul_le_mul_of_nonneg_left (widen x w p) (sq_nonneg C)
  linarith only [l,g,sq_nonneg (x/w)]

theorem beam_le_bell {φ C : ℝ} {x y : Space}
    (h : dist x y ≤ C * (1 + |transverse φ x|)) :
    beam φ (Spatial.back x) ≤ bellCost C ^ 2 * bell (x-y) := by
  have p := light_pos
  rw [dist_eq_norm] at h
  have b : 1+‖x-y‖^2 ≤ bellCost C * (1+(transverse φ x/(40*SI.light))^2) :=
    decay (by positivity) (norm_nonneg _) h
  rw [beam_back,bell,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) b _

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

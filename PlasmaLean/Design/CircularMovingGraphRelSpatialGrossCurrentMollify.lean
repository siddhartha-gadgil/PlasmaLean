/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentRay

/-! # Smoothing a compensated potential without losing the prescribed vector field -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


open scoped Convolution

variable {f : Field} {g : ℝ × Space → ℝ}

def average (b : ContDiffBump (0 : ℝ × Space)) (g : ℝ × Space → ℝ) :=
  b.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ),Measure.addHaar] g

def tilt (b : ContDiffBump (0 : ℝ × Space)) (f : Field) (g : ℝ × Space → ℝ)
    (x : ℝ × Space) := average b g x + f.L * b.rOut * SI.light * x.1

theorem supports (b : ContDiffBump (0 : ℝ × Space)) (p : ℝ × Space)
    (h : b.normed Measure.addHaar p ≠ 0) : ‖p‖ ≤ b.rOut := by
  have k : p ∈ Function.support (b.normed Measure.addHaar) := h
  rw [b.support_normed_eq,mem_ball,dist_zero_right] at k
  exact k.le

theorem integrable (b : ContDiffBump (0 : ℝ × Space)) (c : Continuous g)
    (x : ℝ × Space) :
    Integrable (fun y => b.normed Measure.addHaar y * g (x-y)) Measure.addHaar :=
  b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ))
    b.continuous_normed c.locallyIntegrable x

theorem adjusted (b : ContDiffBump (0 : ℝ × Space)) (u : b.rOut ≤ 1)
    (c : Continuous g) (h : Compensates f g) :
    ContDiff ℝ ∞ (tilt b f g) ∧ Direction f.v (tilt b f g) := by
  have cc : ContDiff ℝ ∞ (tilt b f g) :=
    (b.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)) b.contDiff_normed c.locallyIntegrable).add
        (contDiff_const.mul contDiff_fst)
  refine ⟨cc,direction cc ?_⟩
  intro x y hx hy
  let w := b.normed Measure.addHaar
  let M := work f x y + f.L * b.rOut * SI.light * (y.1-x.1)
  have i : Integrable w Measure.addHaar := b.integrable_normed
  have a : average b g x ≤ average b g y + M := by
    have e : (∫ p, w p * M ∂Measure.addHaar) = M := by
      rw [integral_mul_const,show (∫ p, w p ∂Measure.addHaar) = 1 from b.integral_normed,one_mul]
    change (∫ p, w p * g (x-p) ∂Measure.addHaar) ≤
      (∫ p, w p * g (y-p) ∂Measure.addHaar) + M
    rw [← e,← integral_add (integrable b c y) (i.mul_const M)]
    apply integral_mono (integrable b c x) ((integrable b c y).add (i.mul_const M))
    intro p
    change w p * g (x-p) ≤ w p * g (y-p) + w p * M
    rw [← mul_add]
    by_cases z : w p = 0
    · rw [z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (shift h hx hy u p (supports b p z)) (b.nonneg_normed _)
  unfold tilt
  unfold M at a
  linarith only [a]

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

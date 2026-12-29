/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMoments

/-! # Scalar and anisotropic velocity responses and their cold limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species
variable {l : ℝ}


variable (b : Mixture)

def Z (l : ℝ) :=
  ((W b.D l + W b.T l)/2 - W b.E l) / (b.moments l).total

def Z₂ (l : ℝ) :=
  ((W₂ b.D l + W₂ b.T l)/2 - W₂ b.E l) / (b.moments l).Q

def ZB (l : ℝ) :=
  ((b.moments l).AE * W b.D l - (b.moments l).AD * W b.E l) / (b.moments l).determinant

theorem smooth_Z : ContDiff ℝ ∞ (Z b) :=
  ((((smooth_W b.D).add (smooth_W b.T)).div_const _).sub (smooth_W b.E)).div
    b.smooth_total fun l => (b.moments l).total_pos.ne'

theorem smooth_Z₂ : ContDiff ℝ ∞ (Z₂ b) :=
  ((((smooth_W₂ b.D).add (smooth_W₂ b.T)).div_const _).sub (smooth_W₂ b.E)).div
    b.smooth_quad fun l => (b.moments l).quad.ne'

theorem smooth_ZB : ContDiff ℝ ∞ (ZB b) :=
  ((contDiff_const.mul (smooth_W b.D)).sub (contDiff_const.mul (smooth_W b.E))).div
    b.smooth_det fun l => (b.moments l).invertible.ne'

theorem cold_ZB : ZB b 0 = 1 / b.D.mass - 1 / b.E.mass := by
  rw [ZB, div_eq_iff (b.moments 0).invertible.ne',cold_W,cold_W]
  simp only [Mixture.moments,Moments.determinant,b.D.cold,b.E.cold]
  have g := b.D.mass_pos
  have h := b.E.mass_pos
  field_simp
  ring


theorem cold_gap :
    let sD := A b.D.law / b.D.mass / 2
    let sT := A b.T.law / b.T.mass / 2
    let sE := A b.E.law / b.E.mass
    (Z b 0 - ZB b 0) * (b.moments 0).total =
      (sD + sT) / b.E.mass + sT / b.T.mass - (sT+sE) / b.D.mass := by
  dsimp only
  rw [sub_mul,Z,div_mul_cancel₀ _ (b.moments 0).total_pos.ne',cold_ZB,
    cold_W,cold_W,cold_W,b.cold_total]
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

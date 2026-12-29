/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLine

/-! # Velocity-velocity and magnetic response moments at all radial scales -/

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


variable (b : Matched.Seed)

def radial2 (m l : ℝ) (u : Space) := reciprocal m l u ^ 2

def W (l : ℝ) := radiusMoment b.law (radial2 b.mass l) 2 / 3

def W₂ (l : ℝ) := (2/15) * radiusMoment b.law (radial2 b.mass l) 4

theorem weight_radial (l : ℝ) : Layer.Radial b.law (radial2 b.mass l) := by
  have r := reciprocal_radial b.radial b.mass_pos l
  exact ⟨r.spherical,r.bounded,r.continuous.pow 2,fun e y => by
    rw [radial2,radial2,r.invariant e]⟩

theorem smooth_moment2 (n : ℕ) :
    ContDiff ℝ ∞ (fun l => radiusMoment b.law (radial2 b.mass l) (2*n)) := by
  let := b.prob
  let g := fun (l : ℝ) (u : Space) => radial2 b.mass l u * ‖u‖^(2*n)
  have z : ContDiff ℝ ∞ (Function.uncurry g) := by
    simp only [g,pow_mul]
    exact (b.smooth_reciprocal.pow 2).mul ((ContDiff.norm_sq ℝ contDiff_snd).pow n)
  have h := ContDiff.parametric_integral (μ:=b.law) b.packet.k subset_rfl
    (measure_ne_top _ _) z
  rw [Measure.restrict_eq_self_of_ae_mem b.lives] at h
  exact h

theorem smooth_W : ContDiff ℝ ∞ (W b) := (smooth_moment2 b 1).div_const _

theorem smooth_W₂ : ContDiff ℝ ∞ (W₂ b) := contDiff_const.mul (smooth_moment2 b 2)

theorem cold_W : W b 0 = A b.law / b.mass^2 := by
  simp only [W,radiusMoment,radial2,reciprocal,Collision.H,zero_smul,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,Real.sqrt_sq b.mass_pos.le,
    integral_const_mul,A_eq]
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

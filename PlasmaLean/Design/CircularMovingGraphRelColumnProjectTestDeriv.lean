/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLift

/-! # Paired streaming derivatives of the transverse lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {F : ℝ × ℝ → ℝ} {φ a b : ℝ → ℝ → ℝ} {T : ℝ}

theorem liftScalar_deriv (c : ContDiff ℝ 1 F) (z : ℝ × ℝ) (v : Tangent)
    (s : ℝ) (x : Space) :
    fderiv ℝ (liftScalar F) (liftPoint (z,v)) (s,x) =
      diskBump.normed volume v * fderiv ℝ F z (s,x 2) +
        F z * fderiv ℝ (diskBump.normed volume) v (lateral x) := by
  let w := liftPoint (z,v)
  have d := ((diskBump.contDiff_normed (μ:=volume) (n:=1)).differentiable
    one_ne_zero (lateralPart w)).hasFDerivAt.comp w lateralPart.hasFDerivAt
  have e := (c.differentiable one_ne_zero (axialPart w)).hasFDerivAt.comp w axialPart.hasFDerivAt
  have j := (d.mul e).fderiv
  change fderiv ℝ (liftScalar F) w = _ at j
  rw [j]
  change diskBump.normed volume (lateral (stack v z.2)) * fderiv ℝ F z (s,x 2)
      + F z * fderiv ℝ (diskBump.normed volume) (lateral (stack v z.2)) (lateral x) = _
  rw [lateral_stack]

theorem liftScalar_off (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {v : Tangent} (d : 1 < ‖v‖) :
    liftScalar F (liftPoint (z,v)) = 0 ∧ fderiv ℝ (liftScalar F) (liftPoint (z,v)) = 0 := by
  have t : 1 < ‖lateralPart (liftPoint (z,v))‖ := by
    change 1 < ‖lateral (stack v z.2)‖
    rwa [lateral_stack]
  have h : liftScalar F =ᶠ[𝓝 (liftPoint (z,v))] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const lateralPart.continuous.norm).mem_nhds t] with y e
    exact not_ne_iff.mp fun j => (not_lt_of_ge (liftScalar_inside y j)) e
  exact ⟨h.eq_of_nhds,by simp [h.fderiv_eq]⟩

/-- Summing derivatives at opposite points retains the same scalar
derivative in time and the normal direction. -/
theorem liftScalar_pair (c : ContDiff ℝ 1 F) (h : Line.Partials φ a b)
    (k : ∀ z, z.1 ∈ Icc 0 T → F z = φ z.1 z.2)
    {z : ℝ × ℝ} (l : z.1 ∈ Ioo 0 T) (v : Tangent) (s : ℝ) (x : Space) :
    fderiv ℝ (liftScalar F) (liftPoint (z,v)) (s,x) +
      fderiv ℝ (liftScalar F) (liftPoint (z,-v)) (s,x) =
      diskBump.normed volume v * (2*(s*a z.1 z.2 + x 2*b z.1 z.2)) := by
  rw [liftScalar_deriv c,liftScalar_deriv c,disk_odd,diskBump.normed_neg,
    scalar_derivative h k l]
  ring

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

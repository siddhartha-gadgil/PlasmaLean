/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicLocal

/-! # Radial tests of the angular generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

variable {W f : Y → ℝ}

theorem rotation_weight (m : ContDiff ℝ ∞ W)
    (rad : ∀ z p q, ‖p‖ = ‖q‖ → W (z,p) = W (z,q))
    (c : ContDiff ℝ ∞ f) (i : Fin 3) (y : Y) :
    rotation i (W*f) y = W y * rotation i f y := by
  have h : rotation i W y = 0 := by
    rw [rotation_eq m]
    exact radial_zero (rad y.1) i _
  unfold rotation at *
  erw [fderiv_mul (m.differentiable (by simp) y) (c.differentiable (by simp) y)]
  simp [h]

/-- The weighted square identity has no derivative loss for radial multipliers. -/
theorem square (m : ContDiff ℝ ∞ W)
    (rad : ∀ z p q, ‖p‖ = ‖q‖ → W (z,p) = W (z,q))
    (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f) :
    (∫ y, W y * f y * angular f y) = -(∫ y, W y * ∑ i, rotation i f y ^ 2) := by
  have l (i : Fin 3) := rotation_parts i
    (show ContDiff ℝ 1 (W*f) from (m.mul c).of_le (by simp))
    ((rotation_smooth c i).of_le (by simp)) (Or.inl s.mul_left)
  have a : (∫ y, ∑ i, (W*f) y * rotation i (rotation i f) y) =
      -(∫ y, ∑ i, rotation i f y * rotation i (W*f) y) := by
    rw [integral_finsetSum _ (fun i _ => (l i).1),
      integral_finsetSum _ (fun i _ => (l i).2.1)]
    simp_rw [fun i => (l i).2.2,Finset.sum_neg_distrib]
  simp_rw [rotation_weight m rad c,
    show ∀ i y, rotation i f y * (W y * rotation i f y) = W y * rotation i f y^2
      from fun i y => by ring,← Finset.mul_sum] at a
  exact a

theorem weighted_square {b : ℝ} (α : ℝ) (pb : 0 < b)
    (m : ContDiff ℝ ∞ W) (off : ∀ y, ‖y.2‖ < b → W y = 0)
    (rad : ∀ z p q, ‖p‖ = ‖q‖ → W (z,p) = W (z,q))
    (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f) :
    (∫ y, W y * (α/‖y.2‖^3) * f y * angular f y) =
      -(∫ y, dissipation α W f y) := by
  have d : ContDiff ℝ ∞ (fun y => W y * (α/‖y.2‖^3)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y.2 = 0
    · have t : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
        continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simpa [h] using pb))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (t.mono fun x hx => by simp [off _ hx])
    exact m.contDiffAt.mul (contDiffAt_const.div
      ((contDiffAt_snd.norm ℝ h).pow 3) (by simp [h]))
  exact square d (fun z p q eq => by simp [rad z p q eq,eq]) c s

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

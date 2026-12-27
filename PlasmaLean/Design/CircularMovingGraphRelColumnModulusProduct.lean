/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusBump
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusWeight

/-! # Product convolution and control of individual shifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Metric
open scoped ContDiff

/-- Unit-mass kernel using separate spatial and momentum scales. -/
def rectangle (δ η : ℝ) (y : Y) := bump δ y.1 * bump η y.2

def productKernel (η : ℝ) := rectangle η η

variable {δ η : ℝ}

theorem rectangle_smooth (δ η : ℝ) : ContDiff ℝ ∞ (rectangle δ η) :=
  ((bump_smooth δ).comp contDiff_fst).mul ((bump_smooth η).comp contDiff_snd)

theorem rectangle_nonneg (p : 0 < δ) (q : 0 < η) (y : Y) :
    0 ≤ rectangle δ η y := mul_nonneg (bump_nonneg p _) (bump_nonneg q _)

theorem rectangle_off (p : 0 < δ) (q : 0 < η) {y : Y} (l : δ ≤ ‖y.1‖ ∨ η ≤ ‖y.2‖) :
    rectangle δ η y = 0 := by
  unfold rectangle
  rcases l with i|i
  · rw [bump_off p i,zero_mul]
  rw [bump_off q i,mul_zero]

theorem rectangle_compact (p : 0 < δ) (q : 0 < η) : HasCompactSupport (rectangle δ η) := by
  refine .of_support_subset_isCompact
    ((isCompact_closedBall (0:ℝ) δ).prod (isCompact_closedBall (0:Space) η)) fun y hy =>
      ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt ?_),mem_closedBall_zero_iff.mpr (le_of_not_gt ?_)⟩
  · exact fun i => hy (rectangle_off p q (Or.inl i.le))
  · exact fun i => hy (rectangle_off p q (Or.inr i.le))

theorem rectangle_integrable (p : 0 < δ) (q : 0 < η) : Integrable (rectangle δ η) :=
  (rectangle_smooth δ η).continuous.integrable_of_hasCompactSupport (rectangle_compact p q)

theorem rectangle_integral (p : 0 < δ) (q : 0 < η) : (∫ y, rectangle δ η y) = 1 := by
  change (∫ y, rectangle δ η y ∂(volume : Measure ℝ).prod volume) = 1
  rw [integral_prod _ (rectangle_integrable p q)]
  simp only [rectangle,integral_const_mul,bump_integral q,mul_one,bump_integral p]

theorem productKernel_off (p : 0 < η) {y : Y} (l : η ≤ ‖y‖) :
    productKernel η y = 0 :=
  rectangle_off p p (le_max_iff.mp l)

theorem productKernel_plateau (p : 0 < η) {y : Y} (l : ‖y‖ ≤ 3*η/4) :
    productKernel η y = height ℝ * height Space / η^4 := by
  rw [productKernel,rectangle,bump_plateau p ((norm_fst_le y).trans l),
    bump_plateau p ((norm_snd_le y).trans l)]
  simp only [Module.finrank_self,Space,finrank_euclideanSpace_fin]
  ring

theorem productKernel_control {ε : ℝ} {f : Y → ℝ} {v : Y} (p : 0 < η) (l : η ≤ ε)
    (m : Measurable f) (i : Integrable f) (hv : ‖v‖ ≤ η) :
    modulus (fun y => w ε ‖y.2‖) f v ≤
      1024 / (volume.real (ball (0:Y) 1) * (height ℝ * height Space)) *
      ∫ u, productKernel η u * modulus (fun y => w ε ‖y.2‖) f u :=
  inverse_kernel p l m i hv (K:=productKernel η) (rectangle_integrable p p)
    (fun _ h => productKernel_off p h.le) (rectangle_nonneg p p)
    (mul_pos (height_pos ℝ) (height_pos Space))
    (fun _ h => (productKernel_plateau p (mem_ball_zero_iff.mp h).le).symm.le)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

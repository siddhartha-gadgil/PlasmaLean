/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulus
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeight

/-! # Two-shift bound for the inverse-square regularized weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Metric

variable {η ε : ℝ} {f : Y → ℝ}

theorem inverse_comparable (p : 0 < η) (l : η ≤ ε) (m : Measurable f) (i : Integrable f) :
    Comparable (fun y => w ε ‖y.2‖) f η 3 := by
  have e := p.trans_le l
  have a : Measurable (fun y : Y => w ε ‖y.2‖) := by unfold w Compensated.w; fun_prop
  refine ⟨a,m,fun y => Compensated.wp _ _,?_,p,by norm_num,?_⟩
  · apply i.abs.bdd_mul a.aestronglyMeasurable (c := (ε^2)⁻¹)
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Compensated.wp _ _)]
    exact (inv_anti₀ (show 0 < ε^2 by positivity) (le_add_of_nonneg_right (sq_nonneg ‖y.2‖)))
  · intro y v h
    apply weight_shift e
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [Prod.snd_add,sub_add_cancel_left,norm_neg]
    exact (norm_snd_le v).trans (h.trans l)

theorem inverse_kernel {v : Y} (p : 0 < η) (l : η ≤ ε) (m : Measurable f) (i : Integrable f)
    (hv : ‖v‖ ≤ η) {K : Y → ℝ} (ik : Integrable K) (off : ∀ y, η < ‖y‖ → K y = 0)
    (nk : ∀ y, 0 ≤ K y) {κ : ℝ} (b : 0 < κ)
    (k : ∀ y ∈ ball (0:Y) (3*η/4), κ / η^4 ≤ K y) :
    modulus (fun y => w ε ‖y.2‖) f v ≤ 1024 / (volume.real (ball (0:Y) 1) * κ) *
      ∫ u, K u * modulus (fun y => w ε ‖y.2‖) f u := by
  have h := inverse_comparable p l m i
  simpa only [show ((1:ℝ)+3)*4^4 = 1024 by norm_num] using
    h.kernel_bound hv (h.integrable_kernel ik off) nk b k

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

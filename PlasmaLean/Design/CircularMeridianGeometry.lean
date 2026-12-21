/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAxis
public import PlasmaLean.Design.CircularRadialBand
public import PlasmaLean.Design.CircularCoilShrink

/-! # An external meridian at unit distance from the circular axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Vacuum Set Construction.Flow.PhaseData

def link := ringPath (coordVec 0) (coordVec 0) (coordVec 2) 1

theorem link_distance (θ t : ℝ) :
    ‖Axis.circle θ - link t‖ ^ 2 = 1 + 2 * ((1 - cos θ) * (1 + cos t)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [Axis.circle, link, ringPath]
  linear_combination sin_sq_add_cos_sq θ + sin_sq_add_cos_sq t

theorem link_dot (θ t : ℝ) :
    inner ℝ (Fields.cross (deriv link t) (Axis.circle θ - link t)) (Axis.tangent θ) =
      (1 - cos θ) * (1 + cos t) - 1 := by
  unfold link
  rw [ring_deriv]
  simp [PiLp.inner_apply, Fin.sum_univ_three, (cross_coords _ _).1,
    (cross_coords _ _).2.1,(cross_coords _ _).2.2, Axis.circle, Axis.tangent,
    ringPath]
  linear_combination cos t * sin_sq_add_cos_sq θ - cos θ * sin_sq_add_cos_sq t

theorem link_clear (θ t : ℝ) : 1 ≤ ‖Axis.circle θ - link t‖ := by
  have p := mul_nonneg (sub_nonneg.mpr (cos_le_one θ)) (show 0 ≤ 1 + cos t by
    linarith [neg_one_le_cos t])
  nlinarith [link_distance θ t, norm_nonneg (Axis.circle θ - link t)]

theorem link_ok {K : Set Space} (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1) :
    LoopOK K link := by
  have ind : LinearIndependent ℝ ![coordVec 0,coordVec 2] := by
    apply Fintype.linearIndependent_iff.mpr
    intro f z i
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at z
    fin_cases i
    · simpa [Forms.coordVec_apply] using congrArg (fun x : Space => x 0) z
    · simpa [Forms.coordVec_apply] using congrArg (fun x : Space => x 2) z
  refine ⟨ring_smooth _ _ _ _,ring_periodic _ _ _ _,
    fun _ _ eq => ring_injective one_pos ind eq,?_,ring_regular one_pos ind⟩
  intro t h
  apply (small _ h).not_ge
  apply (Metric.le_infDist mirrorAxis_nonempty).mpr
  rintro _ ⟨θ,_,rfl⟩
  rw [dist_comm,dist_eq_norm]
  exact link_clear θ t

end PlasmaLean.Circular.CoilControl

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapCuts

/-! # A uniform integrable majorant with a shrinking angular defect -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


theorem origin (A : ℝ) (_a : 1 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ B ≥ (0:ℝ), ∃ ρ > (0:ℝ), 2*ρ ≤ 1 ∧
      ∃ J : Space → ℝ, Integrable J ∧ (∀ p, 0 ≤ J p) ∧ (∫ p, J p) ≤ C ∧
        ∀ p : Space, ‖p‖ ≤ A →
          2 + (1 / ‖p‖^2) + (if ‖p‖ ≤ 2*ρ then B / ‖p‖^2 else 0) ≤ J p := by
  let D := ball (0:Space) (A+1)
  let H := D.indicator (fun p : Space => 2 + 1 / ‖p‖^2)
  have ci : IntegrableOn (fun _ : Space => (2:ℝ)) D volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hi : Integrable H := (ci.add (AngleTest.majorant (A+1) 1)).integrable_indicator
    measurableSet_ball
  have hp : ∀ p, 0 ≤ H p := fun p => indicator_nonneg (fun q _ => by positivity) p
  refine ⟨(∫ p, H p)+1,add_nonneg (integral_nonneg hp) zero_le_one,?_⟩
  intro B b
  let g := D.indicator (fun p : Space => B / ‖p‖^2)
  have gi : Integrable g := (AngleTest.majorant (A+1) B).integrable_indicator measurableSet_ball
  have gp : ∀ p, 0 ≤ g p := fun p => indicator_nonneg (fun q _ => by positivity) p
  let F := fun r : ℝ => (closedBall (0:Space) (2*r)).indicator g
  have fi : ∀ r, Integrable (F r) := fun r => gi.indicator measurableSet_closedBall
  have fp (r : ℝ) (p : Space) : 0 ≤ F r p := indicator_nonneg (fun x _ => gp x) p
  have tend : Tendsto (fun r => ∫ p, F r p) (𝓝[>] 0) (𝓝 (∫ _ : Space, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun r => (fi r).aestronglyMeasurable) _ gi
    · apply ae_of_all
      intro p
      by_cases h : p = 0
      · subst p
        have e : ∀ r, F r 0 = 0 := by
          intro r
          simp [F,g]
        simp [e]
      have y : 0 < ‖p‖/2 := by have := norm_pos_iff.mpr h; positivity
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT y] with r k
      have out : p ∉ closedBall (0:Space) (2*r) := by
        rw [mem_closedBall,dist_zero_right]
        linarith [k.2]
      exact (indicator_of_notMem out g).symm
    · apply Eventually.of_forall
      intro r
      apply ae_of_all
      intro p
      rw [Real.norm_eq_abs,abs_of_nonneg (fp r p)]
      exact indicator_le_self' (fun x _ => gp x) _
  rw [integral_zero] at tend
  have I : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ρ,h,k⟩ := (I.and
    (tend.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨ρ,h.1,by linarith [h.2],fun p => H p+F ρ p,hi.add (fi ρ),
    fun p => add_nonneg (hp p) (fp ρ p),?_,?_⟩
  · rw [integral_add hi (fi ρ)]
    exact add_le_add_right k.le _
  · intro p l
    have u : p ∈ D := by unfold D; rw [mem_ball,dist_zero_right]; linarith
    dsimp only
    simp [H,F,g,u]
    split
    next c =>
      have m : p ∈ closedBall (0:Space) (2*ρ) := by rw [mem_closedBall,dist_zero_right]; exact c
      rw [indicator_of_mem m,indicator_of_mem u]
    next c =>
      have m : p ∉ closedBall (0:Space) (2*ρ) := by rw [mem_closedBall,dist_zero_right]; exact c
      rw [indicator_of_notMem m]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

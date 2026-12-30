/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGround
public import PlasmaLean.Design.CircularMovingGraphCoreJets
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-! # Interior first derivatives from the weak gradient norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

theorem small_harmonic {Ω S : Set Space} (vac : VacuumField Ω F) (inc : Ω ⊆ U)
    (cp : IsCompact S) (ss : S ⊆ Ω) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P, VacuumField Ω P → ∀ a : gradientSpace U,
      ‖a‖ ^ 2 < δ → (∀ᵐ y ∂volume.restrict Ω, P y = F y + a.val y) →
      ∀ y ∈ S, ‖P y - F y‖ < ε ∧ ‖fderiv ℝ P y - fderiv ℝ F y‖ < ε := by
  obtain ⟨T,ct,it,_,d,pd,go⟩ := core_first vac cp ss pe
  obtain ⟨r,pr,inside⟩ := ct.exists_cthickening_subset_open vac.isOpen it
  have m : 0 < volume.real (ball (0 : Space) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ pr).ne' measure_ball_lt_top.ne
  refine ⟨_,mul_pos m (sq_pos_of_pos pd),?_⟩
  intro P vp a ha eq
  apply go P (vp.mono isOpen_interior (interior_subset.trans it))
  intro y hy
  have cb := (closedBall_subset_cthickening hy r).trans inside
  have bo := ball_subset_closedBall.trans cb
  have est := ((vp.sub vac).harmonicOnNhd.mono cb).measureReal_ball_mul_norm_sq_le_setIntegral
    (μ := volume)
  have ne : volume.real (ball y r) = volume.real (ball (0 : Space) r) := by
    rw [measureReal_def, Measure.addHaar_ball_center]
    rfl
  have int := (memLp_two_iff_integrable_sq_norm (Lp.memLp a.val).aestronglyMeasurable).mp
    (Lp.memLp a.val)
  have norm : (∫ x in U, ‖a.val x‖ ^ 2) = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change _ = ⟪a.val,a.val⟫
    rw [L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have lt : volume.real (ball (0 : Space) r) * ‖P y - F y‖ ^ 2 <
      volume.real (ball (0 : Space) r) * d ^ 2 := by
    rw [ne] at est
    refine est.trans_lt ?_
    calc
      _ = ∫ x in ball y r, ‖a.val x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset bo eq] with z hz
        simp only [Pi.sub_apply,hz,add_sub_cancel_left]
      _ ≤ ∫ x in U, ‖a.val x‖ ^ 2 := setIntegral_mono_set int
        (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall fun _ h => inc (bo h))
      _ = _ := norm
      _ < _ := ha
  exact lt_of_pow_lt_pow_left₀ 2 pd.le (lt_of_mul_lt_mul_left lt m.le)

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

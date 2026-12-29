/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCollar

/-! # Integrating value and derivative bounds on a compact cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set Space} {G : Space → Space → Space} {z : Space}

theorem cylinder_estimate (c : IsCompact K) {F : Space × ℝ → E}
    (i : IntegrableOn F (K ×ˢ times)) {m : Space → ℝ} (j : IntegrableOn m K)
    (h : ∀ y ∈ K, (∫ t in times, ‖F (y,t)‖) ≤ m y) :
    ‖∫ p in K ×ˢ times, F p‖ ≤ ∫ y in K, m y := by
  have r : Integrable F ((volume.restrict K).prod (volume.restrict times)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact i
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (norm_integral_le_integral_norm _).trans
  rw [integral_prod _ r.norm]
  exact setIntegral_mono_on r.norm.integral_prod_left j c.measurableSet h

theorem Localized.average_derivative (d : Localized G) (c : IsCompact K) (z : Space) :
    IntegrableOn (fun p => fderiv ℝ (fun x => piece G x p) z) (K ×ˢ times) ∧
    HasFDerivAt (average K G) (∫ p in K ×ˢ times, fderiv ℝ (fun x => piece G x p) z) z :=
  compact_derivative (c.prod time_compact) isOpen_univ (f := piece G)
    (fun x _ p hp => d.piece_smooth x p (time_pos hp.2)) (mem_univ z)

theorem average_estimate (d : Localized G) (c : IsCompact K)
    {m n : Space → ℝ} (i : IntegrableOn m K) (j : IntegrableOn n K)
    (h : ∀ y ∈ K, (∫ t in times, ‖piece G z (y,t)‖) ≤ m y ∧
      (∫ t in times, ‖fderiv ℝ (fun x => piece G x (y,t)) z‖) ≤ n y) :
    ‖average K G z‖ ≤ ∫ y in K, m y ∧
    ‖fderiv ℝ (average K G) z‖ ≤ ∫ y in K, n y := by
  obtain ⟨a,b⟩ := d.average_derivative c z
  rw [b.fderiv]
  exact ⟨cylinder_estimate c (d.piece_integrable c z) i (fun y k => (h y k).1),
    cylinder_estimate c a j (fun y k => (h y k).2)⟩

theorem Localized.fibre (d : Localized G) (z y : Space) :
    IntegrableOn (fun t => ‖piece G z (y,t)‖) times ∧
    IntegrableOn (fun t => ‖fderiv ℝ (fun x => piece G x (y,t)) z‖) times := by
  let i := ContinuousLinearMap.inl ℝ Space (Space × ℝ)
  have u : Continuous (fun t : ℝ => (z,y,t)) := by fun_prop
  constructor
  · refine ContinuousOn.integrableOn_compact time_compact ?_
    intro t ht
    exact (((d.piece_smooth z (y,t) (time_pos ht)).continuousAt.comp (f := fun t : ℝ => (z,y,t)) u.continuousAt).norm
      ).continuousWithinAt
  · let D := fun t => (fderiv ℝ (Function.uncurry (piece G)) (z,y,t)).comp i
    have e : ContinuousOn D times := fun t ht =>
      ((((d.piece_smooth z (y,t) (time_pos ht)).continuousAt_fderiv
        (by simp)).comp (f := fun t : ℝ => (z,y,t)) u.continuousAt).clm_comp continuousAt_const).continuousWithinAt
    refine ContinuousOn.integrableOn_compact time_compact (e.norm.congr ?_)
    intro t ht
    have r : HasFDerivAt (fun x => (x,y,t)) i z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (y,t) z)
    have t₀ := (d.piece_smooth z (y,t) (time_pos ht)).differentiableAt (by simp)
    have g := t₀.hasFDerivAt.comp z (f := fun x => (x,y,t)) r
    exact congrArg norm g.fderiv

theorem time_constant {F : ℝ → ℝ} {M : ℝ} (i : IntegrableOn F times) (p : 0 ≤ M)
    (h : ∀ t ∈ times, F t ≤ M) : (∫ t in times, F t) ≤ M := by
  have l := setIntegral_mono_on i (g:=fun _ => M)
    (integrableOn_const time_compact.measure_lt_top.ne) time_compact.measurableSet h
  rw [setIntegral_const,smul_eq_mul] at l
  refine l.trans (mul_le_of_le_one_left p ?_)
  norm_num [times,Real.volume_real_Icc]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

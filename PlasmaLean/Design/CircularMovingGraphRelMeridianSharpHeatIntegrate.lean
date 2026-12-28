/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatSlice

/-! # Integrating a Gaussian envelope against arbitrary velocity weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable {m γ : ℝ} {ρ : Space → ℝ}

theorem majorant_cont (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ) (pb : 0 < b)
    (s z : ℝ) :
    Continuous (fun w : Space × Space => envelopeAt pa m γ s b z w.2 (w.1 1)) := by
  have h := (envelope_cont pa pm pg pb s z).comp
    (show Continuous (fun w : Space × Space => (w.2,w.1 1)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at h
  exact h

theorem majorant_int (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (s z : ℝ) (j : Integrable ρ (PhaseMoment.cap D)) :
    Integrable (fun w : Space × Space => ρ w.2 * envelopeAt pa m γ s b z w.2 (w.1 1))
      ((volume.restrict (closedBall (0:Space) (R+1))).prod (PhaseMoment.cap D)) := by
  let B := closedBall (0:Space) (R+1)
  have i : Integrable (fun _ => (1:ℝ)) (volume.restrict B) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have g := majorant_cont pa pm pg pb s z
  obtain ⟨k,hk⟩ := ((isCompact_closedBall (0:Space) (R+1)).prod
    (isCompact_closedBall (0:Space) D)).exists_bound_of_continuousOn g.continuousOn
  have q := i.mul_prod j
  simp only [one_mul] at q
  refine q.mul_bdd g.aestronglyMeasurable (c:=k) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_closedBall),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with u l r
  exact hk u ⟨l,ball_subset_closedBall r⟩

theorem majorant_bound (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (s z : ℝ) (j : Integrable ρ (PhaseMoment.cap D))
    (p : ∀ᵐ p ∂PhaseMoment.cap D, 0 ≤ ρ p)
    {F : Space → ℝ}
    (h : ∀ᵐ x, ‖F x‖ ≤ (closedBall (0:Space) (R+1)).indicator
      (fun x => ∫ p, ρ p * envelopeAt pa m γ s b z p (x 1) ∂PhaseMoment.cap D) x) :
    ‖∫ x, F x‖ ≤ (∫ p, ρ p ∂PhaseMoment.cap D) * (sheetArea R * cost) := by
  have i := majorant_int (R:=R) pa pm pg pb s z j
  have k := (integrable_indicator_iff measurableSet_closedBall).mpr i.integral_prod_left
  refine (norm_integral_le_of_norm_le k h).trans ?_
  rw [integral_indicator measurableSet_closedBall,← integral_prod _ i,integral_prod_symm _ i,
    ← integral_mul_const]
  refine integral_mono_ae i.integral_prod_right (j.mul_const _) ?_
  filter_upwards [p] with q l
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (envelope_integral pa pm pg pb R s z q) l

theorem majorant_constant (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (s z : ℝ) (c : 0 ≤ K)
    {F : Space → ℝ}
    (h : ∀ᵐ x, ‖F x‖ ≤ (closedBall (0:Space) (R+1)).indicator
      (fun x => ∫ p, K * envelopeAt pa m γ s b z p (x 1) ∂PhaseMoment.cap D) x) :
    ‖∫ x, F x‖ ≤ (PhaseMoment.cap D).real univ * K * (sheetArea R * cost) := by
  have k := majorant_bound pa pm pg pb s z (integrable_const K) (ae_of_all _ fun _ => c) h
  rwa [integral_const,smul_eq_mul] at k

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

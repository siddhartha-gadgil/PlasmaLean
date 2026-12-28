/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatIntegrate

/-! # A spatial bound for each term of the kinetic identity -/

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

variable {m γ : ℝ}

theorem product_bound (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (s z : ℝ) {F G : Space → Space → ℝ} (pm₀ : 0 ≤ M) (pk : 0 ≤ K)
    (h : ∀ᵐ x, ∀ᵐ p ∂PhaseMoment.cap D, ‖F x p‖ ≤ M ∧
      ‖G x p‖ ≤ (closedBall (0:Space) (R+1)).indicator
        (fun x => K * envelopeAt pa m γ s b z p (x 1)) x) :
    ‖∫ x, ∫ p, F x p * G x p ∂PhaseMoment.cap D‖ ≤
      (PhaseMoment.cap D).real univ * (M*K) * (sheetArea R * cost) := by
  apply majorant_constant pa pm pg pb s z (mul_nonneg pm₀ pk)
  filter_upwards [h] with x hx
  by_cases l : x ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem l]
    have q : Continuous (fun p => (M*K) * envelopeAt pa m γ s b z p (x 1)) := by
      have k := (envelope_cont pa pm pg pb s z).comp
        (show Continuous (fun p : Space => (p,x 1)) by fun_prop)
      simp only [Function.comp_def,Function.uncurry] at k
      exact continuous_const.mul k
    have j : Integrable (fun p => M*K * envelopeAt pa m γ s b z p (x 1)) (PhaseMoment.cap D) :=
      (q.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    apply norm_integral_le_of_norm_le j
    filter_upwards [hx] with p hp
    rw [indicator_of_mem l] at hp
    rw [norm_mul,mul_assoc]
    exact mul_le_mul hp.1 hp.2 (norm_nonneg _) pm₀
  rw [indicator_of_notMem l]
  have w : (∫ p, F x p * G x p ∂PhaseMoment.cap D) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with p hp
    rw [indicator_of_notMem l] at hp
    exact mul_eq_zero_of_right _ (norm_le_zero_iff.mp hp.2)
  rw [w,norm_zero]

theorem bell_envelope (p : 0 < u) (x : ℝ) : bell u x ≤ envelope u x := by
  unfold envelope
  have := sqrt_pos_of_pos p
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_le_of_nonneg (le_abs_self _) (by positivity)


theorem probe_bound (pa : 0 < a) (pr : 0 < R) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (L T z t : ℝ) (x p : Space) :
    ‖probe pa (Flux.cap pr) L T b z m γ (t,x,p)‖ ≤
      (closedBall (0:Space) (R+1)).indicator
        (fun x => 1 * envelopeAt pa m γ (T-t) b z p (x 1)) x := by
  by_cases h : x ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem h,one_mul,probe,packet,profile,Real.norm_eq_abs]
    have l := variance_pos (spread_pos pa pm pg) pb (T-t) p
    have q : |Spatial.clock t| ≤ 1 := by
      rw [abs_of_nonneg Spatial.clock.nonneg]
      exact Spatial.clock.le_one
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (gate_bounds pa L p).1,abs_of_pos (bell_pos l _)]
    have u := mul_nonneg (gate_bounds pa L p).1 (bell_pos l (shift (normal m) (T-t) (x 1-z) p)).le
    apply le_trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) u) q)
    apply le_trans (mul_le_of_le_one_left u (mask_bound pr x))
    exact (mul_le_of_le_one_left (bell_pos l _).le (gate_bounds pa L p).2).trans (bell_envelope l _)
  rw [probe_off pa pr _ _ _ _ _ _ _ _ h,norm_zero,indicator_of_notMem h]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

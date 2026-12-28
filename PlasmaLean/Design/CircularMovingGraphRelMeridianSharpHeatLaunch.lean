/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatInitial

/-! # Launch control without a lower time cutoff -/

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

theorem paired (v : Spatial.Profiles d par f M N D) (pa : 0 < a)
    (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i) (T t z : ℝ) (g : Space) :
    measured f (trial pa pr D T b z α g i) t =
      ∫ x, ∫ p, v.f i t (x+g) p *
        probe pa (Flux.cap pr) D T b z (masses i) (α i) (t,x,p) ∂PhaseMoment.cap D := by
  have j := (trial_regular pa pr pb pα D T z g).1
  have e := fun y h => trial_off pa pr D T b z α g (i:=i) (j:=y) h
  unfold measured
  simp_rw [phase_at v j e t]
  rw [← integral_add_right_eq_self _ g]
  simp_rw [trial_at]

theorem launched (v : Spatial.Profiles d par f M N D)
    (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i)
    {ρ : Space → ℝ} (j : Integrable ρ) (q : ∀ p, 0 ≤ ρ p) (l : (∫ p, ρ p ∂PhaseMoment.cap D) ≤ 4)
    (h : ∀ᵐ x, ∀ᵐ p, ‖f 0 x (i,p)‖ ≤ ρ p)
    (T z : ℝ) (g : Space) :
    |measured f (trial pa pr D T b z α g i) 0| ≤ 4*(sheetArea R * cost) := by
  rw [paired v pa pr pb pα,←Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (mul_nonneg (sheetArea_nonneg R) cost_nonneg))
  apply majorant_bound pa (masses_pos i) pα pb (T-0) z j.restrict (ae_of_all _ q)
  have a₀ : ∀ᵐ x, ∀ᵐ p, ‖f 0 (x+g) (i,p)‖ ≤ ρ p :=
    (measurePreserving_add_right volume g).quasiMeasurePreserving.ae h
  filter_upwards [a₀] with x hx
  by_cases l : x ∈ closedBall (0:Space) (R+1)
  · rw [indicator_of_mem l]
    let G := fun p => envelopeAt pa (masses i) (α i) (T-0) b z p (x 1)
    have c : Continuous G := by
      have u := (majorant_cont pa (masses_pos i) pα pb (T-0) z).comp
        (show Continuous (fun p : Space => (x,p)) by fun_prop)
      simp only [Function.comp_def] at u
      exact u
    obtain ⟨K,k⟩ := (isCompact_closedBall (0:Space) D).exists_bound_of_continuousOn c.continuousOn
    have n : Integrable (fun p => ρ p * G p) (PhaseMoment.cap D) :=
      j.restrict.mul_bdd c.aestronglyMeasurable ((ae_restrict_mem measurableSet_ball).mono
        fun p hp => k p (ball_subset_closedBall hp))
    apply norm_integral_le_of_norm_le n
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_of_ae (v.phase i 0 (x+g)),
      ae_restrict_mem measurableSet_ball] with p hd he hp
    rw [norm_mul]
    rw [he,indicator_of_mem hp] at hd
    have e := probe_bound pa pr (masses_pos i) pα pb D T z 0 x p
    rw [indicator_of_mem l,one_mul] at e
    exact mul_le_mul hd e (norm_nonneg _) (q p)
  simp [indicator_of_notMem l,probe_off pa pr _ _ _ _ _ _ _ _ l]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

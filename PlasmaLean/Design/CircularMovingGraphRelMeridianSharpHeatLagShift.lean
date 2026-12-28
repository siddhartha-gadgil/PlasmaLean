/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatShift

/-! # Uniform displacement of measured probes at positive lag -/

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

theorem paired_ball (v : Spatial.Profiles d par f M N D) (pa : 0 < a)
    (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i) (T t z : ℝ) (g : Space) :
    measured f (trial pa pr D T b z α g i) t =
      ∫ x in closedBall (0:Space) (R+1), ∫ p, v.f i t (x+g) p *
        probe pa (Flux.cap pr) D T b z (masses i) (α i) (t,x,p) ∂PhaseMoment.cap D := by
  rw [paired v pa pr pb pα]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [probe_off pa pr _ _ _ _ _ _ _ _ hx]

theorem paired_int (v : Spatial.Profiles d par f M N D) (pa : 0 < a)
    (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i) (T t z : ℝ) (g : Space) :
    IntegrableOn (fun x => ∫ p, v.f i t (x+g) p *
      probe pa (Flux.cap pr) D T b z (masses i) (α i) (t,x,p)
        ∂PhaseMoment.cap D) (closedBall (0:Space) (R+1)) := by
  have m : Measurable (fun z : Space × Space => v.f i t (z.1+g) z.2) :=
    (v.meas_f i).comp (show Measurable (fun z : Space × Space => ((t,z.1+g),z.2)) by fun_prop)
  have c := (probe_smooth pa pr pb (masses_pos i) pα D T z).continuous
  have w := (m.mul (c.measurable.comp
    (show Measurable (fun z : Space × Space => (t,z.1,z.2)) by fun_prop)))
  obtain ⟨K,k⟩ := (probe_compact pa pr D T b z (masses i) (α i)).exists_bound_of_continuous c
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (R+1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine Integrable.of_bound w.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (M*K * (PhaseMoment.cap D).real univ) ?_
  filter_upwards with x
  apply norm_integral_le_of_norm_le_const
  filter_upwards [f_bound v i t (x+g)] with p e
  rw [norm_mul]
  exact mul_le_mul e (k _) (norm_nonneg _) ((norm_nonneg _).trans e)

theorem lag_shift (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i)
    (pM : 0 ≤ M) (D : ℝ) (ps : 0 < s) :
    ∃ B ≥ (0:ℝ), ∀ {d : Calibrated} {par : Parameters} {f : ℝ → Space → Cell}
      {N t T b : ℝ}, Spatial.Profiles d par f M N D → 0 < b → T-t = s →
      ∀ (z w : ℝ) (g : Space), |measured f (trial pa pr D T b z α g i) t -
        measured f (trial pa pr D T b w α g i) t| ≤ B * |z-w| := by
  obtain ⟨C,c,l⟩ := probe_dist pa pr pα D ps
  let V := (PhaseMoment.cap D).real univ
  let U := volume.real (closedBall (0:Space) (R+1))
  have pV : 0 ≤ V := measureReal_nonneg
  have pU : 0 ≤ U := measureReal_nonneg
  refine ⟨M*C*V*U,by positivity,?_⟩
  intro d par f N t T b v pb h z w g
  rw [paired_ball v pa pr pb pα,paired_ball v pa pr pb pα,←Real.norm_eq_abs,
    ← integral_sub (paired_int v pa pr pb pα T t z g) (paired_int v pa pr pb pα T t w g),
    show M*C*V*U*|z-w| = M*(C*|z-w|)*V*U by ring]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro x _
  have j (r : ℝ) := f_int v i t (x+g) ((probe_smooth pa pr pb (masses_pos i) pα D T r
    ).continuous.comp (show Continuous (fun p : Space => (t,x,p)) by fun_prop))
  simp only [Function.comp_def] at j
  rw [← integral_sub (j z) (j w)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [f_bound v i t (x+g),ae_restrict_mem measurableSet_ball] with p e hp
  rw [←mul_sub,norm_mul,Real.norm_eq_abs (_-_)]
  exact mul_le_mul e (l pb h z w x p (ball_subset_closedBall hp)) (abs_nonneg _) pM


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

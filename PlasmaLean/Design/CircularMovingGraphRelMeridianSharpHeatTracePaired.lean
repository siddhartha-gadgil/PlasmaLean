/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceBell

/-! # Paired signed readings for a fixed sample -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

variable (v : Spatial.Profiles d par f M N D)

theorem paired (pb : 0 < b) (pα : 0 < α i) (T t z : ℝ) :
    measured f (trial σ T b z α i) t =
      ∫ x in closedBall (0:Space) (R+1), ∫ p, v.f i t x p *
        probe σ T b z (masses i) (α i) (t,x,p) ∂PhaseMoment.cap D := by
  have j := (trial_regular σ pb pα T z).1
  have e := fun y h => trial_off σ T b z α (i:=i) (j:=y) h
  unfold measured
  simp_rw [phase_at v j e t,trial_at]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [probe_off σ _ _ _ _ _ _ _ hx]

theorem paired_int (pb : 0 < b) (pα : 0 < α i) (T t z : ℝ) :
    IntegrableOn (fun x => ∫ p, v.f i t x p * probe σ T b z (masses i) (α i) (t,x,p)
        ∂PhaseMoment.cap D) (closedBall (0:Space) (R+1)) := by
  have m : Measurable (fun z : Space × Space => v.f i t z.1 z.2) :=
    (v.meas_f i).comp (show Measurable (fun z : Space × Space => ((t,z.1),z.2)) by fun_prop)
  have c := (probe_smooth σ pb (masses_pos i) pα T z).continuous
  have w := (m.mul (c.measurable.comp
    (show Measurable (fun z : Space × Space => (t,z.1,z.2)) by fun_prop)))
  obtain ⟨K,k⟩ := (probe_compact σ T b z (masses i) (α i)).exists_bound_of_continuous c
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (R+1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine Integrable.of_bound w.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (M*K * (PhaseMoment.cap D).real univ) ?_
  filter_upwards with x
  apply norm_integral_le_of_norm_le_const
  filter_upwards [f_bound v i t x] with p e
  rw [norm_mul]
  exact mul_le_mul e (k _) (norm_nonneg _) ((norm_nonneg _).trans e)

def massCap (R M D : ℝ) :=
  M * (PhaseMoment.cap D).real univ * volume.real (closedBall (0:Space) (R+1))

theorem massCap_nonneg (R : ℝ) (pM : 0 ≤ M) (D : ℝ) : 0 ≤ massCap R M D :=
  mul_nonneg (mul_nonneg pM measureReal_nonneg) measureReal_nonneg

include v in
theorem paired_diff {c w : ℝ} (pb : 0 < b) (pc : 0 < c) (pα : 0 < α i) (pM : 0 ≤ M)
    (bound : ∀ x p : Space, p ∈ closedBall (0:Space) D →
      |probe σ T b z (masses i) (α i) (t,x,p) -
        probe σ T c w (masses i) (α i) (t,x,p)| ≤ K) :
    |measured f (trial σ T b z α i) t - measured f (trial σ T c w α i) t| ≤
      massCap R M D * K := by
  rw [paired σ v pb pα,paired σ v pc pα,←Real.norm_eq_abs,
    ← integral_sub (paired_int σ v pb pα T t z) (paired_int σ v pc pα T t w),
    show massCap R M D * K =
      M*K * (PhaseMoment.cap D).real univ * volume.real (closedBall (0:Space) (R+1))
      by unfold massCap; ring]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro x _
  have j {b : ℝ} (p : 0 < b) (r : ℝ) := f_int v i t x ((probe_smooth σ p (masses_pos i) pα T r
    ).continuous.comp (show Continuous (fun p : Space => (t,x,p)) by fun_prop))
  simp only [Function.comp_def] at j
  rw [← integral_sub (j pb z) (j pc w)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [f_bound v i t x,ae_restrict_mem measurableSet_ball] with p e hp
  rw [←mul_sub,norm_mul,Real.norm_eq_abs (_-_)]
  exact mul_le_mul e (bound x p (ball_subset_closedBall hp)) (abs_nonneg _) pM


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

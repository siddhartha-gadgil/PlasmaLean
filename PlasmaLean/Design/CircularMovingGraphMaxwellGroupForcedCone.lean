/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupPropagation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric

def localize (a : Space) (R : ℝ) (u : State) : State :=
  ((Lp.memLp u).indicator (measurableSet_ball (x:=a) (ε:=R)).nullMeasurableSet).toLp _

theorem localized (a : Space) (R : ℝ) (u : State) :
    ∀ᵐ x, localize a R u x = (ball a R).indicator (⇑u) x := by
  unfold localize
  exact MemLp.coeFn_toLp _

def localization (a : Space) (R : ℝ) : State →L[ℝ] State :=
  LinearMap.mkContinuous (E:=State) (F:=State)
    { toFun := localize a R
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [localized a R (u+v), localized a R u, localized a R v,
          Lp.coeFn_add u v,Lp.coeFn_add (localize a R u) (localize a R v)] with x h i j l m
        rw [h,m,Pi.add_apply,i,j]
        by_cases b : x ∈ ball a R <;> simp only [indicator,b,ite_true,ite_false,l,Pi.add_apply,add_zero]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [localized a R (c • u), localized a R u, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (localize a R u)] with x h i j l
        rw [RingHom.id_apply,h,l,Pi.smul_apply,i]
        by_cases b : x ∈ ball a R <;> simp only [indicator,b,ite_true,ite_false,j,Pi.smul_apply,smul_zero] }
    1 (by
      intro u
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [localized a R u] with x h
      change ‖localize a R u x‖ ≤ _
      rw [h]
      by_cases b : x ∈ ball a R <;> simp [b])

theorem local_norm (a : Space) (R : ℝ) (u : State) :
    ‖localization a R u‖ ^ 2 = ballEnergy a R u := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ), L2.inner_def,← integral_re (L2.integrable_inner _ _),
    ballEnergy,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [localized a R u] with x h
  rw [inner_self_eq_norm_sq]
  change ‖localize a R u x‖ ^ 2 = _
  rw [h]
  by_cases b : x ∈ ball a R <;> simp [b]

theorem cone_norm (a : Space) (R : ℝ) {s t : ℝ} (h : s ≤ t) (u : State) :
    ‖localization a (R-t) (free (t-s) u)‖ ≤ ‖localization a (R-s) u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [local_norm,local_norm]
  simpa only [sub_zero,sub_sub_sub_cancel_right,free_zero,
    show R-s-(t-s) = R-t by ring] using
    (finite_speed u a (R-s) (sub_nonneg.mpr h))

theorem forced_cone (a : Space) (R : ℝ) (u : State) {g : ℝ → State} {t : ℝ}
    (ht : 0 ≤ t) (c : IntervalIntegrable g volume 0 t)
    {b : ℝ → ℝ} (m : IntervalIntegrable b volume 0 t)
    (h : ∀ᵐ s : ℝ, s ∈ Ioc 0 t → ‖localization a (R-s) (g s)‖ ≤ b s) :
    ‖localization a (R-t) (forced u g t)‖ ≤
      ‖localization a R u‖ + ∫ s in (0:ℝ)..t, b s := by
  have i : IntervalIntegrable (fun s => free (t-s) (g s)) volume 0 t := by
    simp_rw [sub_eq_add_neg,group]
    rw [intervalIntegrable_iff]
    exact (free t).toContinuousLinearMap.integrable_comp (intervalIntegrable_iff.mp (back_int c))
  rw [duhamel_int u c,map_add,← (localization a (R-t)).intervalIntegral_comp_comm i]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using cone_norm a R ht u
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ m
  filter_upwards [h] with s j l
  exact (cone_norm a R l.2 (g s)).trans (j l)

theorem localization_bound (a : Space) (R : ℝ) (u : State) :
    ‖localization a R u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [localized a R u] with x h
  change ‖localize a R u x‖ ≤ _
  rw [h]
  by_cases b : x ∈ ball a R <;> simp [b]

theorem localization_cont (a : Space) :
    Continuous (fun p : ℝ × State => localization a p.1 p.2) := by
  have m (u : State) (R : ℝ) :
      Tendsto (fun r => localization a r u) (𝓝 R) (𝓝 (localization a R u)) := by
    refine l2lim (f:=fun r x => (ball a r).indicator (⇑u) x)
      (Eventually.of_forall fun r => localized a r u) ?_ (sq_int u) ?_
    · filter_upwards [localized a R u, (show ∀ᵐ x, dist x a ≠ R from
        ae_iff.mpr (by simpa [sphere] using Measure.addHaar_sphere volume a R))] with x h d
      change Tendsto _ _ (𝓝 (localize a R u x))
      rw [h]
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne d with q|q
      · filter_upwards [lt_mem_nhds q] with r j
        rw [indicator_of_mem (mem_ball.mpr q),indicator_of_mem (mem_ball.mpr j)]
      filter_upwards [gt_mem_nhds q] with r j
      rw [indicator_of_notMem (mt mem_ball.mp (not_lt.mpr q.le)),
        indicator_of_notMem (mt mem_ball.mp (not_lt.mpr (le_of_lt j)))]
    filter_upwards with r
    filter_upwards [localized a R u] with x h
    change ‖_ - localize a R u x‖^2 ≤ _
    rw [h]
    by_cases i : x ∈ ball a R <;> by_cases j : x ∈ ball a r <;> simp [i,j]
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have y := ((continuous_snd.tendsto p).dist
    (tendsto_const_nhds (x:=p.2))).add (((m p.2 p.1).comp
      (continuous_fst.tendsto p)).dist (tendsto_const_nhds (x:=localization a p.1 p.2)))
  simp only [dist_self,add_zero] at y
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) y
  refine (dist_triangle _ (localization a q.1 p.2) _).trans (add_le_add_left ?_ _)
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact localization_bound _ _ _

theorem localized_int (a : Space) (R : ℝ) {g : ℝ → State} {t : ℝ}
    (c : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (fun s => ‖localization a (R-s) (g s)‖) volume 0 t := by
  apply IntervalIntegrable.norm
  refine c.mono_fun ?_ (Eventually.of_forall fun s => localization_bound _ _ _)
  have y : AEStronglyMeasurable (fun s => R-s) (volume.restrict (uIoc 0 t)) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable
  exact (localization_cont a).comp_aestronglyMeasurable
    (y.prodMk (intervalIntegrable_iff.mp c).aestronglyMeasurable)

theorem finite_speed_forced (a : Space) (R : ℝ) (u : State) {g : ℝ → State} {t : ℝ}
    (ht : 0 ≤ t) (c : IntervalIntegrable g volume 0 t) :
    ‖localization a (R-t) (forced u g t)‖ ≤ ‖localization a R u‖ +
      ∫ s in (0:ℝ)..t, ‖localization a (R-s) (g s)‖ :=
  forced_cone a R u ht c (localized_int a R c) (ae_of_all _ fun _ _ => le_rfl)

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

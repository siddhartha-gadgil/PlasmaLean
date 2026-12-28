/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatStock

/-! # Compact spatial stock underlying a terminal reading -/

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

variable (v : Spatial.Profiles d par f M N D)

def mask (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g x : Space) :=
  Flux.cap pr x * portion v pa i T (x+g)

theorem mask_off (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g : Space)
    (h : X ∉ closedBall (0:Space) (R+1)) : mask v pa pr i T g X = 0 := by
  have l : (Flux.cap pr).rOut ≤ dist X 0 := (lt_of_not_ge h).le
  rw [mask,(Flux.cap pr).zero_of_le_dist l,zero_mul]

theorem mask_bounds (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g X : Space) :
    0 ≤ mask v pa pr i T g X ∧ mask v pa pr i T g X ≤ stock (f T (X+g)) i := by
  have u := portion_bounds v pa i T (X+g)
  exact ⟨mul_nonneg (Flux.cap pr).nonneg u.1,
    (mul_le_of_le_one_left u.1 (Flux.cap pr).le_one).trans u.2⟩

theorem meas_f_shift (i : Fin 6) (t : ℝ) (g : Space) :
    Measurable (fun z : Space × Space => v.f i t (z.1+g) z.2) :=
  (v.meas_f i).comp (show Measurable (fun z : Space × Space => ((t,z.1+g),z.2)) by fun_prop)

theorem mask_meas (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g : Space) :
    Measurable (mask v pa pr i T g) := by
  have m := (meas_f_shift v i T g).mul ((gate_smooth pa D).continuous.measurable.comp
    (measurable_snd (α:=Space)))
  exact (Flux.cap pr).continuous.measurable.mul (measurable_const.mul
    m.stronglyMeasurable.integral_prod_right.measurable)

include v in
theorem stock_int (i : Fin 6) (T : ℝ) (g : Space) (R z b : ℝ) :
    IntegrableOn (fun x => stock (f T (x+g)) i) (patch R z b) := by
  have m : Measurable (fun x => stock (f T (x+g)) i) := by
    simp_rw [stock_eq v]
    exact measurable_const.mul (meas_f_shift v i T g).stronglyMeasurable.integral_prod_right.measurable
  have : IsFiniteMeasure (volume.restrict (patch R z b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (patch_compact ..).measure_lt_top⟩
  refine Integrable.of_bound m.aestronglyMeasurable (ceiling M D) ?_
  filter_upwards with x
  have u := stock_bounds v i T (x+g)
  rw [Real.norm_eq_abs,abs_of_nonneg u.1]
  exact u.2

include v in
theorem carriers_int (T : ℝ) (g : Space) (R z b : ℝ) :
    IntegrableOn (fun x => carriers (f T (x+g))) (patch R z b) := by
  simp_rw [stock_sum]
  exact integrable_finsetSum _ fun i _ => stock_int v i T g R z b

theorem mask_int (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g : Space) :
    Integrable (mask v pa pr i T g) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (R+1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ..).measure_lt_top⟩
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=closedBall 0 (R+1)) ?_
    (fun _ h => mask_off v pa pr i T g h)
  refine Integrable.of_bound (mask_meas v pa pr i T g).aestronglyMeasurable (ceiling M D) ?_
  filter_upwards with x
  have u := mask_bounds v pa pr i T g x
  rw [Real.norm_eq_abs,abs_of_nonneg u.1]
  exact u.2.trans (stock_bounds v i T (x+g)).2

theorem mask_total (pa : 0 < a) (pr : 0 < R) (i : Fin 6) (T : ℝ) (g : Space) :
    (∫ x, mask v pa pr i T g x) ≤ ceiling M D * volume.real (closedBall (0:Space) (R+1)) := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ h => mask_off v pa pr i T g h)]
  apply le_trans (le_abs_self _)
  rw [←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall ..).measure_lt_top
  intro x _
  have u := mask_bounds v pa pr i T g x
  rw [Real.norm_eq_abs,abs_of_nonneg u.1]
  exact u.2.trans (stock_bounds v i T (x+g)).2


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

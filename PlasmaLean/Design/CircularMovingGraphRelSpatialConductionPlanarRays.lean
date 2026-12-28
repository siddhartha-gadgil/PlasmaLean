/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProbe

/-! # Transport identity for the opening probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

theorem test_end (ph : 0 < h) (small : 4*h ≤ T) (x : ℝ) : test h (T,x) = 0 :=
  by_contra fun n => (support ph ((by positivity : 0 ≤ 4*h).trans small) n).1.not_ge small

theorem integral_test (ph : 0 < h) (T : ℝ) :
    (∫ z, test h z ∂Planar.slab T) ≤ 32 * (exp 1 * exp 1) * h^2 := by
  let R := Icc 0 (4*h) ×ˢ Icc (-(4*h)) (4*h)
  have mm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have s : Planar.slab T ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have finite : volume R < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have cost := ((integrableOn_const (C := exp 1*exp 1) finite.ne).integrable_indicator mm).mono_measure s
  apply (integral_mono_of_nonneg (ae_of_all _ (nonneg h)) cost ?_).trans
  · rw [integral_indicator_const _ mm,smul_eq_mul]
    have le : (Planar.slab T).real R ≤ volume.real R := ENNReal.toReal_mono finite.ne (s R)
    apply (mul_le_mul_of_nonneg_right le (by positivity)).trans
    unfold R
    rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
      sub_zero,max_eq_left (by linarith),max_eq_left (by linarith)]
    exact le_of_eq (by ring)
  filter_upwards [Line.slab_interior T] with z hz
  by_cases m : z ∈ R
  · rw [indicator_of_mem m]
    exact upper h z
  rw [indicator_of_notMem m]
  apply le_of_not_gt
  intro a
  obtain ⟨b,c,_⟩ := support ph hz.1.le a.ne'
  exact m ⟨⟨hz.1.le,b.le⟩,abs_le.mp c.le⟩

theorem weight_cont (h v : ℝ) : Continuous (weight h v) :=
  (((smooth h).continuous_fderiv (by simp)).clm_apply continuous_const).neg

theorem weight_int (ph : 0 < h) (T v : ℝ) : Integrable (weight h v) (Planar.slab T) :=
  Line.Window.integrable (φ := fun t x => weight h v (t,x))
    ⟨4*h,fun _ l _ a => weight_zero (off ph _ l _ a) _⟩ (weight_cont h v)

/-- Along a free ray, the integrated weight is exactly the initial
value of the test. -/
theorem ray (ph : 0 < h) (small : 4*h ≤ T) (v x : ℝ) :
    (∫ t in Ioc 0 T, weight h v (t,x+v*t)) = test h (0,x) := by
  let f := fun t => -test h (t,x+v*t)
  have diff (t) : HasDerivAt f (weight h v (t,x+v*t)) t := by
    have d : HasDerivAt (fun t => (t,x+v*t)) (1,v) t :=
      (hasDerivAt_id' t).prodMk (by simpa using (((hasDerivAt_id' t).const_mul v).const_add x))
    exact (((smooth h).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t d).neg
  have int : IntervalIntegrable (fun t => weight h v (t,x+v*t)) volume 0 T :=
    ((weight_cont h v).comp
    (show Continuous (fun t => (t,x+v*t)) by fun_prop)).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_of_le ((by positivity : 0 ≤ 4*h).trans small),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => diff t) int]
  simp [f,test_end ph small]

/-- A transport identity without imposing any regularity on the carried
one-dimensional profile beyond integrability of the pairing. -/
theorem pull (ph : 0 < h) (small : 4*h ≤ T) (v : ℝ) (f : ℝ → ℝ)
    (int : Integrable (fun z => weight h v z * f (z.2-v*z.1)) (Planar.slab T)) :
    (∫ z, weight h v z * f (z.2-v*z.1) ∂Planar.slab T) = ∫ x, test h (0,x) * f x := by
  rw [Line.by_rays int v]
  simp only [add_sub_cancel_right,integral_mul_const,ray ph small]

theorem weight_mass (ph : 0 < h) (small : 4*h ≤ T) (v : ℝ) :
    (∫ z, weight h v z ∂Planar.slab T) = ∫ x : ℝ, test h (0,x) := by
  rw [Line.by_rays (weight_int ph T v) v]
  simp only [ray ph small]

theorem weight_phase (ph : 0 < h) (T R : ℝ) (i : Fin 6) :
    Integrable (fun y => weight h (Front.velocity i y.2) y.1) (Front.region T R) := by
  let K := (Icc 0 T ×ˢ Icc (-(4*h)) (4*h)) ×ˢ closedBall (0:Space) R
  have cf : Continuous (fun y : RayPoint => weight h (Front.velocity i y.2) y.1) := by
    have a := (smooth h).continuous_fderiv (by simp)
    have b := (V_smooth (masses_pos i)).continuous
    have v : Continuous (Front.velocity i) := (PiLp.continuous_apply 2 _ 2).comp b
    exact ((a.comp continuous_fst).clm_apply
      (continuous_const.prodMk (v.comp continuous_snd))).neg
  have k : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have dom : Front.region T R ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono (by rw [Measure.volume_eq_prod]
                                exact Measure.prod_mono Measure.restrict_le_self le_rfl)
      Measure.restrict_le_self
  apply ((cf.continuousOn.integrableOn_compact (μ:=volume) k).integrable_indicator
    k.measurableSet).mono_measure dom |>.congr
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  unfold Front.region
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with y t p
  rw [indicator_apply_eq_self]
  intro n
  have a : 4*h < |y.1.2| := lt_of_not_ge fun q => n ⟨⟨Ioo_subset_Icc_self t,
    abs_le.mp q⟩,ball_subset_closedBall p⟩
  exact weight_zero (off ph _ (Ioo_subset_Icc_self t) _ a) _

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformDiscard

/-! # Planar majorant for smoothing, time and velocity truncation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real
variable {T R L C B : ℝ} {f g : Domain → ℝ}

def price (L C : ℝ) (n : ℕ) (f g : Domain → ℝ) (x : Domain) :=
  |f x - g x| + C * discard n L x

def charge (L C : ℝ) (n : ℕ) (f g : Domain → ℝ) (x : ℝ × ℝ) :=
  ∫ p in closedBall (0:Space) L, price L C n f g (x,p)

theorem price_meas (n : ℕ) (a : Measurable f) (b : Measurable g) :
    Measurable (price L C n f g) :=
  (a.sub b).norm.add (measurable_const.mul (discard_meas n L))

theorem price_bound (n : ℕ) (h : ∀ x, |f x| ≤ B) (k : ∀ x, ‖g x‖ ≤ R) (x : Domain) :
    |price L C n f g x| ≤ B + R + |C| := by
  have l := discard_range n L x
  unfold price
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_abs]
    exact (abs_sub ..).trans (add_le_add (h x) (k x))
  rw [abs_mul,abs_of_nonneg l.1]
  exact mul_le_of_le_one_right (abs_nonneg _) l.2

theorem charge_regular (n : ℕ) (a : Measurable f) (b : Measurable g)
    (h : ∀ x, |f x| ≤ B) (k : ∀ x, ‖g x‖ ≤ R) :
    Measurable (charge L C n f g) ∧
    (∀ x, IntegrableOn (fun p => price L C n f g (x,p)) (closedBall 0 L)) ∧
    (∀ x t, Integrable (plane (charge L C n f g) x t)) := by
  have m : Measurable (charge L C n f g) :=
    (price_meas n a b).stronglyMeasurable.integral_prod_right'.measurable
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have i (x) : IntegrableOn (fun p => price L C n f g (x,p)) (closedBall 0 L) :=
    Integrable.of_bound ((price_meas n a b).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (B+R+|C|) (ae_of_all _ fun _ => price_bound n h k _)
  refine ⟨m,i,fun x t => (integrable_indicator_iff measurableSet_ball).mpr ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball x t)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine Integrable.of_bound (m.comp (show Measurable (fun y : Space => (t-‖y-x‖,y 2)) by
    fun_prop)).aestronglyMeasurable
    (∫ _ in closedBall (0:Space) L, B+R+|C|) ?_
  filter_upwards with y
  exact norm_integral_le_of_norm_le (integrable_const _)
    (ae_of_all _ fun p => price_bound n h k _)

theorem small_charge (T R L : ℝ) (p : 0 ≤ T) (a : Measurable f)
    (h : ∀ x, |f x| ≤ B) (pc : 0 ≤ C) {ε : ℝ} (pe : 0 < ε) :
    ∃ (g : Domain → ℝ) (n : ℕ), HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      IntegrableOn (charge L C n f g) (Icc 0 T ×ˢ Icc (-R) R) ∧
      (∀ x t, Integrable (plane (charge L C n f g) x t)) ∧
      flatCost T R (charge L C n f g) ≤ ε := by
  have cp : IsCompact (slabBall T R L) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have : IsFiniteMeasure (volume.restrict (slabBall T R L)) :=
    isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
  have i : IntegrableOn f (slabBall T R L) :=
    Integrable.of_bound a.aestronglyMeasurable B (ae_of_all _ h)
  let d := ε/(2*(2*π*T+1))
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨g,k,s,e⟩ := smooth_close i pd
  obtain ⟨b,u⟩ := k.exists_bound_of_continuous s.continuous
  obtain ⟨n,j⟩ := (((discarded T R L).const_mul C).eventually
    (gt_mem_nhds (show C*0 < d by simpa using pd))).exists
  obtain ⟨_,_,v⟩ := charge_regular (L:=L) (C:=C) n a s.continuous.measurable h u
  have o : IntegrableOn (discard n L) (slabBall T R L) :=
    Integrable.of_bound (discard_meas n L).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_of_nonneg (discard_range n L x).1).trans_le (discard_range n L x).2)
  have y := (i.sub (s.continuous.integrable_of_hasCompactSupport k)).abs
  simp only [Pi.sub_apply] at y
  have z : IntegrableOn (price L C n f g) (slabBall T R L) := y.add (o.const_mul C)
  have eq : (∫ x in slabBall T R L, price L C n f g x) ≤ 2*d := by
    unfold price
    rw [integral_add y (o.const_mul C),integral_const_mul,two_mul]
    exact add_le_add e j.le
  unfold IntegrableOn slabBall at z
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at z
  refine ⟨g,n,k,s,z.integral_prod_left,v,?_⟩
  have nn (x) : 0 ≤ charge L C n f g x := integral_nonneg fun _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg pc (discard_range n L _).1)
  unfold flatCost
  simp_rw [abs_of_nonneg (nn _)]
  unfold charge
  rw [← integral_prod _ z,Measure.prod_restrict]
  have l : 2*(2*π*T+1)*d = ε := mul_div_cancel₀ _ (by positivity)
  exact (mul_le_mul_of_nonneg_left eq (by positivity : 0 ≤ 2*π*T)).trans (by nlinarith)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform

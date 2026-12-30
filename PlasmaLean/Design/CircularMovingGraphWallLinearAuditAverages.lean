/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotionDerivative

/-! # A uniform bound for localized integral averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}

theorem finite (cp : IsCompact (closure D)) : IsFiniteMeasure (volume.restrict D) :=
  isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top cp.measure_lt_top.ne
    (measure_mono subset_closure))

def volumeFactor (L : ℝ) := L ^ Module.finrank ℝ Space * volume.real (ball (0 : Space) 1)

theorem volume_pos (q : 0 ≤ L) : 0 ≤ volumeFactor L :=
  mul_nonneg (pow_nonneg q _) measureReal_nonneg

theorem volume_estimate (D : Set Space) (q : 0 ≤ L) (p : 0 < t) (x : Space) :
    (volume.restrict D).real (closedBall x (L*t)) ≤
      t ^ Module.finrank ℝ Space * volumeFactor L := by
  unfold Measure.real
  rw [Measure.restrict_apply measurableSet_closedBall]
  refine (measureReal_mono inter_subset_left (measure_closedBall_lt_top.ne)).trans ?_
  rw [Measure.real,Measure.addHaar_closedBall _ _ (mul_nonneg q p.le),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg q p.le) _),mul_pow]
  unfold volumeFactor Measure.real
  exact le_of_eq (by ring)

def near (D : Set Space) (G : Space → ℝ) (r : ℝ) (x : Space) :=
  ∫ y in closedBall x r, G y ∂volume.restrict D

theorem near_int (cp : IsCompact (closure D))
    (g : Integrable G (volume.restrict D)) (r : ℝ) :
    Integrable (near D G r) (volume.restrict D) ∧
      (∫ x in D, near D G r x) =
        ∫ y in D, (volume.restrict D).real (closedBall y r) * G y := by
  let := finite cp
  let J (x y : Space) := (closedBall x r).indicator G y
  have e : Function.uncurry J = {z : Space × Space | dist z.2 z.1 ≤ r}.indicator
      (fun z => G z.2) := by
    ext z
    simp [J,indicator,mem_closedBall,Function.uncurry]
  have i : Integrable (Function.uncurry J)
      ((volume.restrict D).prod (volume.restrict D)) := by
    rw [e]
    exact (g.comp_snd _).indicator
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have u : near D G r = fun x => ∫ y in D, J x y :=
    funext fun x => (integral_indicator measurableSet_closedBall).symm
  rw [u]
  refine ⟨i.integral_prod_left,?_⟩
  rw [integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards with y
  have l : (fun x => J x y) = (closedBall y r).indicator (fun _ => G y) := by
    ext x
    simp [J,indicator,mem_closedBall,dist_comm x y]
  rw [l,integral_indicator_const _ measurableSet_closedBall,smul_eq_mul]

theorem near_sq_int (cp : IsCompact (closure D)) (g : MemLp G 2 (volume.restrict D))
    (q : 0 ≤ L) (p : 0 < t) :
    (∫ x in D, near D (fun y => G y ^ 2) (L*t) x) ≤
      t ^ Module.finrank ℝ Space * volumeFactor L * ∫ y in D, G y ^ 2 := by
  rw [(near_int cp g.integrable_sq (L*t)).2,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (g.integrable_sq.const_mul _) ?_
  · filter_upwards with y
    exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  filter_upwards with y
  exact mul_le_mul_of_nonneg_right (volume_estimate D q p y) (sq_nonneg _)

theorem near_sq (cp : IsCompact (closure D)) (g : MemLp G 2 (volume.restrict D))
    (q : 0 ≤ L) (p : 0 < t) (x : Space) :
    near D G (L*t) x ^ 2 ≤
      t ^ Module.finrank ℝ Space * volumeFactor L * near D (fun y => G y ^ 2) (L*t) x := by
  let := finite cp
  exact (TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq G _ (measure_ne_top _ _)
    g.integrable_sq.integrableOn).trans
    (mul_le_mul_of_nonneg_right (volume_estimate D q p x)
      (integral_nonneg fun _ => sq_nonneg _))

theorem uniform_sq (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (g : MemLp G 2 (volume.restrict D)) (q : 0 ≤ L) (p : 0 < t)
    {F : Space → ℝ} {A : ℝ}
    (a : ∀ x ∈ D, 0 ≤ F x) (b : ∀ x ∈ D, F x ≤ A * (scale t * near D G (L*t) x)) :
    (∫ x in D, F x ^ 2) ≤ (A * volumeFactor L)^2 * ∫ y in D, G y ^ 2 := by
  let C := t ^ Module.finrank ℝ Space * volumeFactor L
  have pos : 0 ≤ C := mul_nonneg (pow_nonneg p.le _) (volume_pos q)
  have i := (near_int cp g.integrable_sq (L*t)).1
  calc
    _ ≤ ∫ x in D, ((A * scale t)^2 * C) * near D (fun y => G y ^ 2) (L*t) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (i.const_mul _) ?_
      filter_upwards [ae_restrict_mem md] with x hx
      refine (pow_le_pow_left₀ (a x hx) (b x hx) 2).trans ?_
      rw [← mul_assoc A, mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (near_sq cp g q p x) (sq_nonneg _)
    _ ≤ ((A * scale t)^2 * C) * (C * ∫ y in D, G y ^ 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (near_sq_int cp g q p) (mul_nonneg (sq_nonneg _) pos)
    _ = _ := by
      unfold C scale
      have a₁ : t ^ Module.finrank ℝ Space ≠ 0 := pow_ne_zero _ p.ne'
      field_simp

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

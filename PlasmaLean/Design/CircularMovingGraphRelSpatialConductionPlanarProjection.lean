/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarOffset

/-! # The signed moment of the free normal offset -/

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

variable {g : Densities} {f : Space → ℝ} {B : ℝ}

def transported (h : ℝ) (i : Fin 6) (f : Space → ℝ) (a : RayPoint → ℝ) (y : RayPoint) :=
  weight h (Front.velocity i y.2) y.1 *
    (offset (Front.velocity i y.2) y.1 * f y.2 * a y)

theorem speed_smooth (i : Fin 6) : ContDiff ℝ ∞ (Front.velocity i) :=
  (contDiff_piLp 2).mp (V_smooth (masses_pos i)) 2

theorem transported_int (ph : 0 < h) (c : Continuous f) {a : RayPoint → ℝ}
    (m : Measurable a) (b : ∀ y, ‖a y‖ ≤ B) (T R : ℝ) (i : Fin 6) :
    Integrable (transported h i f a) (Front.region T R) := by
  have u : Continuous (fun y : RayPoint => Front.velocity i y.2) :=
    (speed_smooth i).continuous.comp continuous_snd
  have v : Continuous (fun y : RayPoint => offset (Front.velocity i y.2) y.1) :=
    continuous_fst.snd.sub (u.mul continuous_fst.fst)
  have w := weight_phase ph T R i
  obtain ⟨A,bf⟩ :=
    (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn c.continuousOn
  apply (w.norm.mul_const (8*h*A*B)).mono'
    (w.aestronglyMeasurable.mul
      (((v.mul (c.comp continuous_snd)).measurable.mul m).aestronglyMeasurable))
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  unfold Front.region
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with y p q
  simp only [Pi.mul_apply,norm_mul]
  by_cases k : weight h (Front.velocity i y.2) y.1 = 0
  · simp [k]
  have n := bf _ (ball_subset_closedBall q)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul _ (b y) (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans n))
  exact mul_le_mul (offset_limit ph p.1.le (speed i y.2) k) n (norm_nonneg _) (by positivity)

def translated (g : Densities) (L h : ℝ) (i : Fin 6) (f : Space → ℝ) :=
  transported h i f (Function.uncurry (Change.density L g i))

theorem translated_int (ph : 0 < h) (c : Continuous f) (b : PhaseBox C g) (T R L : ℝ)
    (i : Fin 6) : Integrable (translated g L h i f) (Front.region T R) :=
  transported_int ph c (Change.density_meas b i L)
    (fun _ => Change.density_bound b i L _ _) T R i

theorem phase_moment (b : PhaseBox C g) (i : Fin 6) (z : ℝ × ℝ)
    (reach : L < R) (c : Continuous f) :
    IntegrableOn (fun p => Change.density L g i z p * f p) (ball (0:Space) R) ∧
    (∫ p in ball (0:Space) R, Change.density L g i z p * f p) =
      integralTest (place i f) (cellsOf L g z) := by
  have m : Measurable (Change.density L g i z) := by
    have h := (Change.density_meas b i L).comp (show Measurable (fun p : Space => (z,p)) by fun_prop)
    exact h
  have d : IntegrableOn (Change.density L g i z) (closedBall (0:Space) R) :=
    IntegrableOn.of_bound (isCompact_closedBall _ _).measure_lt_top
      m.aestronglyMeasurable C (ae_of_all _ (Change.density_bound b i L z))
  refine ⟨(d.mul_continuousOn c.continuousOn (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall,?_⟩
  rw [Change.pair_density b]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have n : p ∉ closedBall (0:Space) L := fun u => hp (closedBall_subset_ball reach u)
  simp [Change.density,indicator_of_notMem n]

def weightedSlot (i : Fin 6) (f : Space → ℝ) (u : Cell) (h : ℝ) (z : ℝ × ℝ) :=
  let a := integralTest (place i f) u
  let b := integralTest (place i (fun p => Front.velocity i p * f p)) u
  let c := integralTest (place i (fun p => Front.velocity i p * (Front.velocity i p * f p))) u
  (-(a * ds (xTest h) z + b * dx (xTest h) z)) +
    (b * ds (tTest h) z + c * dx (tTest h) z)

/-- Eliminate the free-streaming part of the generator with two tests. -/
theorem project (b : PhaseBox C g) (i : Fin 6) (h : ℝ) (z : ℝ × ℝ)
    (reach : L < R) (c : Continuous f) :
    (∫ p in ball (0:Space) R, translated g L h i f (z,p)) =
    weightedSlot i f (cellsOf L g z) h z := by
  obtain ⟨iu,au⟩ := phase_moment b i z reach c
  obtain ⟨iv,av⟩ := phase_moment (f:=fun p => Front.velocity i p * f p)
    b i z reach ((speed_smooth i).continuous.mul c)
  obtain ⟨iw,aw⟩ := phase_moment (f:=fun p => Front.velocity i p * (Front.velocity i p * f p))
    b i z reach ((speed_smooth i).continuous.mul ((speed_smooth i).continuous.mul c))
  unfold weightedSlot
  dsimp only
  rw [← au,← av,← aw,← integral_mul_const,← integral_mul_const,← integral_mul_const,
    ← integral_mul_const,← integral_add (iu.integrable.mul_const _) (iv.integrable.mul_const _),
    ← integral_add (iv.integrable.mul_const _) (iw.integrable.mul_const _),← integral_neg]
  erw [← integral_add ((iu.integrable.mul_const (ds (xTest h) z)).add
      (iv.integrable.mul_const (dx (xTest h) z))).neg ((iv.integrable.mul_const
      (ds (tTest h) z)).add (iw.integrable.mul_const (dx (tTest h) z)))]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [translated,transported,Function.uncurry,Pi.neg_apply,Pi.add_apply]
  linear_combination (f p * Change.density L g i z p) *
    (transport_offset h (Front.velocity i p) z).symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

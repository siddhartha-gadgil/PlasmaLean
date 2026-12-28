/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarReaction

/-! # An integrable velocity witness for ballistic convergence -/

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

variable {g : Densities} {w : Space → ℝ} {A : ℝ}

def high (w : Space → ℝ) (A : ℝ) : Space → ℝ :=
  {p | A < |w p|}.indicator (fun p => |w p|)

def tail (w : Space → ℝ) (L A : ℝ) := ∫ p in closedBall (0:Space) L, high w A p

theorem high_int (m : Measurable w) (j : IntegrableOn w (closedBall 0 L)) (A : ℝ) :
    IntegrableOn (high w A) (closedBall 0 L) :=
  j.integrable.abs.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp m))

theorem tail_limit (m : Measurable w) (j : IntegrableOn w (closedBall 0 L)) :
    Tendsto (tail w L) atTop (𝓝 0) := by
  have h : Tendsto (tail w L) atTop
      (𝓝 (∫ _ in closedBall (0:Space) L, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=high w) (fun p => |w p|)
      (Eventually.of_forall (fun A => (high_int m j A).aestronglyMeasurable)) _ j.integrable.abs
    · filter_upwards with p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |w p|] with A hA
      simp [high,indicator,not_lt.mpr hA]
    filter_upwards with A
    filter_upwards with p
    by_cases h : A < |w p| <;> simp [high,indicator,h]
  simpa only [integral_zero] using h

def moment (g : Densities) (L : ℝ) (i : Fin 6) (w : Space → ℝ) (z : ℝ × ℝ) :=
  ∫ p in closedBall (0:Space) L, g i z p * w p

theorem moment_int (b : PhaseBox C g) (i : Fin 6) (z : ℝ × ℝ)
    (j : IntegrableOn w (closedBall 0 L)) :
    IntegrableOn (fun p => g i z p * w p) (closedBall 0 L) := by
  apply j.integrable.bdd_mul ((b i).1.of_uncurry_left.aestronglyMeasurable) (c:=C)
  filter_upwards with p
  rw [Real.norm_of_nonneg ((b i).2 z p).1]
  exact ((b i).2 z p).2

theorem symmetric_moment (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) (z : ℝ × ℝ)
    (odd : ∀ p, w (halfTurn p) = -w p) :
    moment (ballistic l r₀) L i w z = 0 := by
  let F (p : Space) := (closedBall (0:Space) L).indicator
    (fun p => ballistic l r₀ i z p * w p) p
  have h : (∫ p, F p) = -(∫ p, F p) := by
    rw [← integral_neg]
    refine Eq.trans (halfTurn.measurePreserving.integral_comp
      halfTurn.toHomeomorph.measurableEmbedding F).symm ?_
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : ‖p‖ ≤ L <;>
      simp [F,indicator,h,odd,turn_ballistic a b]
  rw [moment,← integral_indicator measurableSet_closedBall]
  change (∫ p, F p) = 0
  linarith

private theorem majorize {a b w C A U : ℝ} (p : |a-b| ≤ C) (u : 0 ≤ U)
    (v : |w| ≤ A + U) : |a*w-b*w| ≤ A*|a-b| + C*U := by
  rw [← sub_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans
  nlinarith [mul_le_mul_of_nonneg_right p u]

theorem moment_price (a : Launch l L) (b : Launch r₀ L) (v : PhaseBox C g)
    (k : PhaseBox A (ballistic l r₀)) (i : Fin 6) (z : ℝ × ℝ)
    (m : Measurable w) (j : IntegrableOn w (closedBall 0 L))
    (odd : ∀ p, w (halfTurn p) = -w p) (pU : 0 ≤ U) :
    |moment g L i w z| ≤
      U * distance g (ballistic l r₀) L i z + (C+A) * tail w L U := by
  have y := moment_int v i z j
  have n := moment_int k i z j
  have t : IntegrableOn (fun p => |g i z p - ballistic l r₀ i z p|) (closedBall 0 L) := by
    have q := ((density_int v i L z).sub (density_int k i L z)).abs.restrict
      (s:=closedBall (0:Space) L)
    apply q.congr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    simp [Change.density,hp]
  rw [← sub_zero (moment g L i w z),← symmetric_moment a b i z odd,
    moment,moment,← integral_sub y n,distance,tail,← integral_const_mul,← integral_const_mul,
    ← integral_add (t.integrable.const_mul _) ((high_int m j U).integrable.const_mul _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((y.integrable.sub n.integrable).abs)
    ((t.integrable.const_mul _).add ((high_int m j U).integrable.const_mul _))
  intro p
  apply majorize
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg ((v i).2 z p).1,abs_of_nonneg ((k i).2 z p).1]
    exact add_le_add ((v i).2 z p).2 ((k i).2 z p).2
  · exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  by_cases q : U < |w p| <;> simp [high,indicator,q,not_lt.mp,pU]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

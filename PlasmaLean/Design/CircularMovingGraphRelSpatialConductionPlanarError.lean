/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarStreaming

/-! # Lorentz contribution on a self-consistent planar solution -/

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
variable {m t T C e L : ℝ} {J : ℝ × ℝ → Space} {X Y : Space} {W : ℝ → Space}

variable {g h : Densities} {A : ℝ}

def phaseError (g h : Densities) (i : Fin 6) (t L : ℝ) :=
  ∫ z in fanRegion t L, |g i z.1 z.2 - h i z.1 z.2|

theorem phase_int (b : PhaseBox C g) (i : Fin 6) (t L : ℝ) :
    Integrable (Function.uncurry (g i)) (volume.restrict (fanRegion t L)) := by
  refine IntegrableOn.of_bound (region_finite t L) (b i).1.aestronglyMeasurable C ?_
  filter_upwards with z
  obtain ⟨u,v⟩ := (b i).2 z.1 z.2
  exact (Real.norm_of_nonneg u).trans_le v

/-- A direct comparison with any second phase profile, including
the one transported freely from the same initial state. -/
theorem force_error (b : PhaseBox C g) (d : PhaseBox A h) (i : Fin 6)
    (e L : ℝ) (hm : 0 < m) (ht : 0 ≤ t)
    (s : ∀ y, W y = if y < 0 then X else Y) :
    |(∫ z in fanRegion t L, forceTerm m W (Kinetic.current e L g) (g i) z) -
      ∫ z in fanRegion t L, freeTerm m X Y (h i) z| ≤
    cubicCost C e L m * t^3 + fanCost m X Y * phaseError g h i t L := by
  refine (abs_sub_le _ _ _).trans (add_le_add (cubic b i e L hm ht s).2 ?_)
  rw [← integral_sub (free_int b i hm X Y t L) (free_int d i hm X Y t L),
    phaseError,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((free_int b i hm X Y t L).integrable.sub
      (free_int d i hm X Y t L).integrable).abs)
    (((phase_int b i t L).sub (phase_int d i t L)).abs.const_mul _) ?_)
  intro z
  simp only [freeTerm,← sub_mul,abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (response_le hm _ _ _) (abs_nonneg _)

def forceTotal (e L t : ℝ) (W : ℝ → Space) (g : Densities) :=
  ∑ i, (charges e i)^2 *
    ∫ z in fanRegion t L, forceTerm (masses i) W (Kinetic.current e L g) (g i) z

def freeTotal (e L t : ℝ) (X Y : Space) (h : Densities) :=
  ∑ i, (charges e i)^2 *
    ∫ z in fanRegion t L, freeTerm (masses i) X Y (h i) z

def price (C e L t : ℝ) (X Y : Space) (g h : Densities) :=
  ∑ i, (charges e i)^2 * (cubicCost C e L (masses i) * t^3 +
    fanCost (masses i) X Y * phaseError g h i t L)

theorem total_error (b : PhaseBox C g) (d : PhaseBox A h) (e L : ℝ) (ht : 0 ≤ t)
    (s : ∀ y, W y = if y < 0 then X else Y) :
    |forceTotal e L t W g - freeTotal e L t X Y h| ≤ price C e L t X Y g h := by
  rw [forceTotal,freeTotal,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (force_error b d i e L (masses_pos i) ht s) (sq_nonneg _)

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

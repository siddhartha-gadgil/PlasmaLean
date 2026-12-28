/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarGap

/-! # A cubic bound on overshoot of the two launch densities -/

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

/-- Twice the distance of a density from the interval between its left
and right launch values. -/
def excess (l r₀ : Seed (charges e)) (i : Fin 6) (p : Space) (g : ℝ) :=
  |g-l.val (i,p)| + |g-r₀.val (i,p)| - gap l r₀ i p

theorem excess_dist (l r₀ : Seed (charges e)) (i : Fin 6) (p : Space) (g : ℝ) :
    excess l r₀ i p g =
      2 * (max (min (l.val (i,p)) (r₀.val (i,p)) - g) 0 +
        max (g - max (l.val (i,p)) (r₀.val (i,p))) 0) := by
  unfold excess gap
  grind

theorem excess_pos (l r₀ : Seed (charges e)) (i : Fin 6) (p : Space) (g : ℝ) :
    0 ≤ excess l r₀ i p g := by
  unfold excess gap
  rw [sub_nonneg,abs_sub_comm g (l.val _)]
  exact abs_sub_le _ _ _

theorem fan_le (hT : h ≤ T) (cap : L < R) :
    volume.restrict (fanRegion h L) ≤ Front.region T R := by
  have eq : Planar.slab T = volume.restrict (Ioc 0 T ×ˢ (univ : Set ℝ)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [Front.region,eq,Measure.prod_restrict,← Measure.volume_eq_prod]
  apply Measure.restrict_mono_set
  intro y hy
  exact ⟨⟨⟨hy.1.1.1,hy.1.1.2.trans hT⟩,mem_univ _⟩,closedBall_subset_ball cap hy.2⟩

theorem speed (i : Fin 6) (p : Space) : |Front.velocity i p| ≤ 1 :=
  (PiLp.norm_apply_le _ _).trans (V_bound (masses_pos i) p)

variable (r : Realization T e M P D Z L d par angle H l r₀) {α : ℝ}

def weightedExcess (i : Fin 6) (h : ℝ) (y : RayPoint) :=
  weight h (Front.velocity i y.2) y.1 *
    excess l r₀ i y.2 (phaseOf (speciesPhase r i) y)

theorem weighted_excess (a : Launch l L) (b : Launch r₀ L)
    (rate : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α)
    (pu : 0 < U) (wide : 2*U < R) (reach : L < U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → 4*h ≤ T → 4*h ≤ Z →
      Integrable (weightedExcess r i h) (Front.region T R) ∧
      (∫ y, weightedExcess r i h y ∂Front.region T R) ≤ K*h^2 := by
  obtain ⟨A,pA,f⟩ := radial_kato r a rate pa pu wide reach
  obtain ⟨B,pB,g⟩ := radial_kato r b rate pa pu wide reach
  refine ⟨A+B,add_nonneg pA pB,?_⟩
  intro h ph hT hZ
  have close := trace_cancel a b i ph pu reach (by linarith : U ≤ R) hZ hT
  have eq : weightedExcess r i h =
      normCost r l i h + normCost r r₀ i h - weightedGap l r₀ i h := by
    funext y
    simp [weightedExcess,normCost,weightedGap,excess,mul_add,mul_sub]
  obtain ⟨af,al⟩ := f h ph
  obtain ⟨bf,bl⟩ := g h ph
  have u := gap_int l r₀ ph T R i
  rw [eq]
  refine ⟨(af.add bf).sub u,?_⟩
  rw [integral_sub' (af.add bf) u,integral_add' af bf,← close]
  linarith

theorem positive_weighted (ph : 0 < h) (R : ℝ) (i : Fin 6) :
    0 ≤ᵐ[Front.region T R] weightedExcess r i h := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  unfold Front.region
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T)] with y hy
  exact mul_nonneg (positive ph hy.1.le (speed i y.2)) (excess_pos _ _ _ _ _)

/-- For every realized planar comparison, integrated overshoot outside
the launch interval is at most cubic near the common interface. This
allows singular angular scattering at any nonnegative amplitude. -/
theorem overshoot (a : Launch l L) (b : Launch r₀ L)
    (rate : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → 4*h ≤ T → 4*h ≤ Z →
      (∫ y in fanRegion h L, excess l r₀ i y.2
        (linePhase r.b r.g i y.1 y.2)) ≤ K*h^3 := by
  let U := |L|+1
  let R := 3*U
  have u : 0 < U := by unfold U; positivity
  have reach : L < U := by unfold U; linarith [le_abs_self L]
  have wide : 2*U < R := by unfold R; linarith
  obtain ⟨K,k,j⟩ := weighted_excess r a b rate pa u wide reach
  refine ⟨K/floor,div_nonneg k floor_pos.le,?_⟩
  intro h ph hT hZ
  obtain ⟨int,bd⟩ := j h ph hT hZ
  have m := fan_le (by linarith : h ≤ T) (by linarith : L < R)
  have w := integral_mono_measure m (positive_weighted r ph R i) int
  apply le_of_mul_le_mul_left _ (div_pos floor_pos ph)
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_ (int.mono_measure m) ?_).trans (w.trans (bd.trans ?_))
  · filter_upwards with y
    exact mul_nonneg (div_pos floor_pos ph).le (excess_pos _ _ _ _ _)
  · filter_upwards [ae_restrict_mem (region_meas h L)] with y hy
    have eq : phaseOf (speciesPhase r i) y = linePhase r.b r.g i y.1 y.2 := by
      exact indicator_of_mem hy.2 _
    rw [weightedExcess,eq]
    exact mul_le_mul_of_nonneg_right (coercive ph hy.1.1 hy.1.2.1 hy.1.2.2
      (speed i y.2)) (excess_pos _ _ _ _ _)
  exact le_of_eq (by have := floor_pos; field_simp)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

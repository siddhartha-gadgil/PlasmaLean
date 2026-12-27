/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTest
public import PlasmaLean.Design.CircularMovingGraphRelFlightStability
public import PlasmaLean.Design.CircularMovingGraphRelFlightLp
import Mathlib.Analysis.InnerProductSpace.Trace


/-! # Shrinking spatial windows for relativistic transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open Fields Collision Average
open scoped RealInnerProductSpace
open Filter Topology
open scoped ENNReal NNReal

variable (μ : Measure Point) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A general restricted norm contraction, with no regularity condition on the target. -/
theorem Driver.local_bound (d : Driver Point) (s t : ℝ) {A B : Set Point}
    (ma : MeasurableSet A) (h : MapsTo (d.run t s) B A) (f : Lp ℝ p μ) :
    eLpNorm (d.transportLp μ p s t f) p (μ.restrict B) ≤ eLpNorm f p (μ.restrict A) := by
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (d.transportLp_ae μ p s t f)),
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f).restrict
      ((d.preserves μ t s).restrict_preimage ma)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

/-- Causal cone estimate retaining all momenta. -/
theorem cone_bound {m : ℝ} (q : ℝ) (E B : Field) (hm : 0 < m)
    (s t : ℝ) (x : Space) {r R : ℝ} (h : r + |t-s| ≤ R) (f : Lp ℝ p μ) :
    eLpNorm ((lorentz q E B hm).transportLp μ p s t f) p
      (μ.restrict (Metric.ball x r ×ˢ univ)) ≤
      eLpNorm f p (μ.restrict (Metric.ball x R ×ˢ univ)) := by
  refine Driver.local_bound μ p _ _ _ (measurableSet_ball.prod MeasurableSet.univ) ?_ _
  intro y hy
  refine ⟨Metric.mem_ball.mpr ((dist_triangle _ y.1 x).trans_lt ?_),mem_univ _⟩
  have b := light q E B hm t s y
  rw [← dist_eq_norm,abs_sub_comm] at b
  exact (add_lt_add_of_le_of_lt b (Metric.mem_ball.mp hy.1)).trans_le (by rwa [add_comm])

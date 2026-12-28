/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSymmetry

/-! # Relativistic moments for the actual six-species launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}


variable {a : Rel.Kernel.Preparation} {c N : ℝ} (z : Rel.Kernel.Zone a c N)

/-- Spherical symmetry is proved for the particular six launch laws.
No spatial regularity at the pressure interface is needed. -/
theorem initial_spherical (i : Fin 6) : Rel.Kernel.Spherical (initialLaw z i) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  have empty (j : Fin 6) (n : (initialLaw z j).real univ = 0) :
      Rel.Kernel.Spherical (initialLaw z j) := by
    have := initial_finite z j
    rw [Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp n)]
    exact fun e => ⟨e.continuous.measurable,Measure.map_zero _⟩
  fin_cases i
  · exact Rel.Kernel.survivorLaw_spherical a.ht _ (z.d.du _ h).1
      (fun e p => (z.d.init₁ (e p)).trans (z.d.init₁ p).symm)
  · exact Rel.Kernel.survivorLaw_spherical a.ht _ (z.d.dv _ h).1
      (fun e p => (z.d.init₂ (e p)).trans (z.d.init₂ p).symm)
  · change Rel.Kernel.Spherical (z.electronFlow 0)
    rw [z.electronFlow_eq h]
    exact (z.profile_laws h).2.spherical
  · exact (z.profile_laws h).1.spherical
  · exact empty 4 (congrFun (initial_counts z) 4)
  · exact empty 5 (congrFun (initial_counts z) 5)

/-- Charge appears twice, once in the observable and once in the force.
The law `initialLaw` is per initial electron and `N` is the zone density. -/
def total (e : ℝ) :=
  ∑ i : Fin 6, (charges e i)^2 * N * massMoment (masses i) (initialLaw z i)

def transverseMoment (e : ℝ) :=
  ∑ i : Fin 6, (charges e i)^2 * N * diagonal (masses i) (initialLaw z i) 1

def reduced (e : ℝ) := total z e - 2 * transverseMoment z e

theorem total_pos {e : ℝ} (he : e ≠ 0) : 0 < total z e := by
  have pn : 0 < N := by linarith [z.density.1]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨0,Finset.mem_univ _,?_⟩
  · exact mul_nonneg (by positivity)
      (integral_nonneg (fun p => (inv_pos.mpr (H_pos (masses_pos i) p)).le))
  have r : (initialLaw z 0).real univ = 1/2 := congrFun (initial_counts z) 0
  have pos : 0 < initialLaw z 0 univ := by
    by_contra! h
    have u := nonpos_iff_eq_zero.mp h
    rw [Measure.real,u,ENNReal.toReal_zero] at r
    norm_num at r
  have := initial_finite z 0
  have p : charges e 0 ≠ 0 := he
  exact mul_pos (by positivity) (massMoment_pos (masses_pos _) pos)

theorem transverse_bound (e : ℝ) : 3 * transverseMoment z e ≤ total z e := by
  have pn : 0 < N := by linarith [z.density.1]
  unfold transverseMoment total
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := initial_finite z i
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (diagonal_three (masses_pos i) (initial_spherical z i))
    (by positivity)

theorem reduced_pos {e : ℝ} (he : e ≠ 0) : 0 < reduced z e := by
  unfold reduced
  linarith [total_pos z he,transverse_bound z e]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

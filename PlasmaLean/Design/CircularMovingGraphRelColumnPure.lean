/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTrace
public import PlasmaLean.Design.CircularMovingGraphRelColumnBand
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertRay

/-! # The projected particle source has no magnetic component -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {k : MaxwellGroup.Kernel} {n : Space} {W : ℝ}

theorem pure_average {J : Space → MaxwellGroup.Fiber} (d : ∀ᵐ x, readB (J x) = 0)
    (x : Space) : readB (∫ y, k.f (x-y) • J y) = 0 := by
  by_cases i : Integrable (fun y => k.f (x-y) • J y)
  · rw [← readB.integral_comp_comm i]
    apply integral_eq_zero_of_ae
    filter_upwards [d] with y e
    simp only [map_smul,e,smul_zero,Pi.zero_apply]
  rw [integral_undef i,map_zero]

theorem pure_observe {J : Current} (d : ∀ᵐ x, readB (J x) = 0) (x : Space) :
    readB (k.observe (k.source J) x) = 0 := by
  apply pure_average
  filter_upwards [k.source_ae J] with y e
  rw [e]
  exact pure_average d y

theorem pure_current (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (f : Total) :
    ∀ᵐ x, readB (current m q pm f x) = 0 := by
  filter_upwards [observe_eq m q pm f,(weighted_int m q pm f).prod_right_ae] with x e j
  change readB (Species.observe m q pm f x) = 0
  rw [e,← readB.integral_comp_comm j]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [Species.weighted,map_smul,Species.weight,map_smul]
  have h (v : Space) : readB (Species.electric v) = 0 := by
    ext i
    fin_cases i <;> simp [readB,Species.electric]
  simp only [h,smul_zero,Pi.zero_apply]

theorem pure_project (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (f : Total) :
    ∀ᵐ x, readB (project k n W (current m q pm f) x) = 0 := by
  filter_upwards [project_ae k n W (current m q pm f)] with x e
  rw [e]
  by_cases s : x ∈ closedBall (0:Space) W
  · rw [indicator_of_mem s]
    exact pure_observe (pure_current m q pm f) _
  rw [indicator_of_notMem s,map_zero]

theorem observe_neg (U : MaxwellGroup.State) (x : Space) :
    k.observe (-U) x = -k.observe U x := by
  unfold MaxwellGroup.Kernel.observe
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg U] with y e
  rw [e,Pi.neg_apply,smul_neg]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

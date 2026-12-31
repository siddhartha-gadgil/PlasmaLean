/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFlux
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCylinder

/-! # Uniform control of the high radial force on spatially confined phase densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {q : Fin 6 → ℝ} {P t A : ℝ} {E : Flight.Field}

/-- Truncate the field in position beyond the reachable set. -/
def test (A : ℝ) (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field) (t : ℝ) (z : Phase) :=
  if z.1 ∈ closedBall 0 A then drive q P E t z else 0

theorem test_meas (A : ℝ) (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field) (t : ℝ) :
    Measurable (test A q P E t) :=
  Measurable.ite (measurableSet_closedBall.preimage measurable_fst)
    (drive_cont q P E t).measurable measurable_const

theorem test_dipole (A : ℝ) (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field) (t : ℝ) :
    Dipole (test A q P E t) := by
  intro x i p θ
  by_cases j : x ∈ closedBall 0 A
  · simpa only [test,j,ite_true,drive] using
      (dipole_linear (fun _ i r => gradient P r * q i) (E.val t) x i p θ)
  simp [test,j]

theorem test_support (p : 0 ≤ P) {z : Phase} (a : test A q P E t z ≠ 0) :
    z ∈ Angular.cylinder A (P+1) ∧ q z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 := by
  by_cases e : z.1 ∈ closedBall 0 A
  · rw [test,ite_eq_left e,drive] at a
    refine ⟨⟨e,mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,?_,?_⟩
    · by_contra! r
      exact a (by rw [gradient_zero (by nlinarith : P^2+1 < ‖z.2.2‖^2),zero_mul,zero_mul])
    · intro j
      exact a (by rw [j,mul_zero,zero_mul])
    · intro j
      exact a (by rw [j,inner_zero_right,mul_zero])
  exact False.elim (a (ite_eq_right e))

/-- Single L² envelope fixed before scattering strengths or regularization. -/
theorem test_bound (q : Fin 6 → ℝ) (p : 0 ≤ P) (A B : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ E : Flight.Field, ∀ t, (∀ y, ‖E.val t y‖ ≤ B) →
      Bound (test A q P E t) C := by
  obtain ⟨K,k,b⟩ := gradient_bound P
  let D := Angular.cylinder A (P+1)
  have c : IsCompact D := Angular.cylinder_compact A (P+1)
  let W := D.indicator (fun _ => K * ‖q‖ * |B|)
  have m : MemLp W 2 ν :=
    memLp_indicator_const _ c.measurableSet.nullMeasurableSet _ (Or.inr c.measure_lt_top.ne)
  refine ⟨Resolved.Angular.size W,size_nonneg _,fun E t j => ?_⟩
  have a (z) : ‖test A q P E t z‖ ≤ ‖W z‖ := by
    by_cases f : test A q P E t z = 0
    · rw [f,norm_zero]
      exact norm_nonneg _
    have d := (test_support p f).1
    rw [test,ite_eq_left d.1,show W z = K * ‖q‖ * |B| from indicator_of_mem d _]
    exact (drive_bound q P E b t z).trans ((mul_le_mul_of_nonneg_left
      ((j _).trans (le_abs_self _)) (by positivity)).trans (le_abs_self _))

  have i : MemLp (test A q P E t) 2 ν :=
    m.mono (test_meas _ _ _ _ _).aestronglyMeasurable (Eventually.of_forall a)
  refine ⟨i,?_⟩
  rw [size_eq i,size_eq m]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [i.coeFn_toLp,m.coeFn_toLp] with z u v
  rw [u,v]
  exact a z

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewEvolution
public import PlasmaLean.Design.CircularMovingGraphActive
public import PlasmaLean.Design.CircularMovingGraphEnergyWave
public import PlasmaLean.Design.CircularMovingGraphWaveConservation
public import PlasmaLean.Design.CircularMovingGraphShiftCompletion

/-! # Evolution on the effective domain of a semibounded action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

open Set
open scoped RealInnerProductSpace


variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {J : X →ₗ[ℝ] Y} {Q : QuadraticForm ℝ X} {c : ℝ} (s : ShiftCompletion J Q c)

instance complete_domain {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (j : V →L[ℝ] Y) : CompleteSpace (Domain j) :=
  (LinearMap.ker j.toLinearMap).isClosed_orthogonal.completeSpace_coe

instance complete_target {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (j : V →L[ℝ] Y) : CompleteSpace (Target j) :=
  (LinearMap.range j.toLinearMap).isClosed_topologicalClosure.completeSpace_coe

def Dynamics : Prop :=
  ∀ (x : Domain s.j) (y : Target s.j), ∃ u v,
    EnergyWave.Solution (embed s.j) c x y u v ∧
    (∀ t : ℝ, 0 ≤ t →
      ‖v t‖^2 + ‖u t‖^2 - c * ‖s.j (u t).val‖^2 =
      ‖y‖^2 + ‖x‖^2 - c * ‖s.j x.val‖^2) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t‖^2 + ‖v t‖^2 ≤
      Real.exp (2 * |c| * t) * (‖x‖^2 + ‖y‖^2)) ∧
    ∀ f g, EnergyWave.Solution (embed s.j) c x y f g →
      EqOn u f (Ici 0) ∧ EqOn v g (Ici 0)

theorem dynamics : Dynamics s := by
  intro x y
  obtain ⟨u,v,sol,growth,uniq⟩ :=
    EnergyWave.evolution (embed s.j) c (injective s.j) (dense s.j) x y
  refine ⟨u,v,sol,?_,?_,uniq⟩
  · intro t ht
    have h := EnergyWave.conservation (embed s.j) c sol.cu sol.cv sol.du sol.dv t ht
    rw [sol.u_zero,sol.v_zero] at h
    exact h
  · intro t ht
    have b := (bound s.j).trans s.bound
    refine (growth t ht).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) b) ht

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

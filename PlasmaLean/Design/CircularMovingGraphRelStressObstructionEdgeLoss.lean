/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeTime

/-! # Pointwise losses from a finite scalar-pressure error budget -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D A W : Set Space} {M R E η l : ℝ} {g : Space → ℝ}
  {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- A detector on a good point gains l times its mass in the plasma.
In the exterior only the trace error remains. A bad point costs at
most the local detector bound R. -/
theorem point_loss {x V : Space} (p : 0 ≤ η) (e : 0 ≤ E) (l' : 0 ≤ l)
    (n : 0 ≤ g x) (m : ‖V‖ ≤ M)
    (r : g x*l + ‖fderiv ℝ g x‖*M ≤ R)
    (inside : x ∉ A → x ∈ D → g x*l ≤ fderiv ℝ g x V)
    (outside : x ∉ A → x ∉ D → ‖V‖ ≤ E*η) :
    D.indicator (fun y => g y*l) x ≤
      fderiv ℝ g x V + ‖fderiv ℝ g x‖ * (E*η) + A.indicator (fun _ => R) x := by
  have q := mul_nonneg (norm_nonneg (fderiv ℝ g x)) (mul_nonneg e p)
  have a := (fderiv ℝ g x).le_opNorm V
  rw [Real.norm_eq_abs] at a
  have b := (abs_le.mp a).1
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    have u := mul_le_mul_of_nonneg_left m (norm_nonneg (fderiv ℝ g x))
    by_cases j : x ∈ D
    · rw [indicator_of_mem j]
      linarith only [r,q,b,u]
    rw [indicator_of_notMem j]
    linarith only [r,q,b,u,mul_nonneg n l']
  rw [indicator_of_notMem h,add_zero]
  by_cases j : x ∈ D
  · rw [indicator_of_mem j]
    exact (inside h j).trans (le_add_of_nonneg_right q)
  rw [indicator_of_notMem j]
  linarith only [b,mul_le_mul_of_nonneg_left (outside h j) (norm_nonneg (fderiv ℝ g x))]

/-- Derivative contributions and the detector mass admit a common
pointwise upper bound on the compact support. -/
theorem loss_bound (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (l M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ tsupport g, g x*l + ‖fderiv ℝ g x‖*M ≤ R := by
  have a : Continuous (fun x => g x*l + ‖fderiv ℝ g x‖*M) :=
    (c.continuous.mul continuous_const).add
      ((c.continuous_fderiv (by simp)).norm.mul continuous_const)
  obtain ⟨R,h⟩ := IsCompact.exists_bound_of_continuousOn k a.continuousOn
  refine ⟨max 0 R,le_max_left _ _,fun x hx => ?_⟩
  exact (le_abs_self _).trans ((h x hx).trans (le_max_right _ _))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

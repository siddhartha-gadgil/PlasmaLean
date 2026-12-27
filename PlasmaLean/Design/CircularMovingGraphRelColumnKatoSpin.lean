/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedSquare

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {χ U H ν : Y → ℝ} {C : Fin 3 → Y → ℝ} {R : ℝ}

def flux (U ν : Y → ℝ) (C : Fin 3 → Y → ℝ) (j : Fin 3) (x : Y) :=
  ν x * rotation j U x + C j x

theorem flux_smooth (u : ContDiff ℝ 2 U) (v : ContDiff ℝ 1 ν)
    (g : ∀ j, ContDiff ℝ 1 (C j)) (j : Fin 3) : ContDiff ℝ 1 (flux U ν C j) :=
  (v.mul ((u.fderiv_right (by norm_num)).clm_apply ((tangent_smooth j).of_le (by simp)))).add (g j)

theorem flux_sum (u : ContDiff ℝ 2 U) (v : ContDiff ℝ 1 ν) (s : SpinFree ν)
    (g : ∀ j, ContDiff ℝ 1 (C j)) (x : Y) :
    (∑ j, rotation j (flux U ν C j) x) =
    ν x * angular U x + ∑ j, rotation j (C j) x := by
  rw [angular,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have a : ContDiff ℝ 1 (rotation j U) :=
    (u.fderiv_right (by norm_num)).clm_apply ((tangent_smooth j).of_le (by simp))
  have z := s.zero v j x
  unfold flux rotation at *
  erw [fderiv_add ((v.mul a).differentiable one_ne_zero x) ((g j).differentiable one_ne_zero x),
    fderiv_mul (v.differentiable one_ne_zero x) (a.differentiable one_ne_zero x)]
  simp [z]

theorem chain (p : 0 < R) (u : ContDiff ℝ 1 U) (h : ContDiff ℝ 1 H)
    (s : SpinFree H) (x : Y) (j : Fin 3) :
    rotation j (fun y => n R (U y-H y)) x = curvature R (U x-H x) * rotation j U x := by
  have b := (n_d p (U x-H x)).comp_hasFDerivAt x
    (((u.differentiable one_ne_zero x).hasFDerivAt).sub (h.differentiable one_ne_zero x).hasFDerivAt)
  have z := s.zero h j x
  unfold rotation at *
  erw [b.fderiv]
  simp [z]

theorem young {r : ℝ} (p : 0 < R) (w : 0 ≤ r) (z : ℝ)
    (D C : Fin 3 → ℝ) (off : r = 0 → ∀ j, C j = 0) :
    -(∑ j, curvature R z * D j * (r * D j + C j)) ≤ R * ∑ j, C j ^ 2 / r := by
  have t := square_young (curvature_pos p z).le w D C off
  have b : curvature R z * (∑ j, C j ^ 2 / r) ≤ R * ∑ j, C j ^ 2 / r :=
    mul_le_mul_of_nonneg_right (curvature_le p z) (by positivity)
  have m : 0 ≤ curvature R z * r * (∑ j, (D j)^2) := by
    have := curvature_pos p z
    positivity
  have e : (∑ j, curvature R z * D j * (r * D j + C j)) =
      curvature R z * r * (∑ j, (D j)^2) + curvature R z * (∑ j, D j*C j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  linarith [show 0 ≤ R * ∑ j, C j ^ 2 / r by positivity]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato

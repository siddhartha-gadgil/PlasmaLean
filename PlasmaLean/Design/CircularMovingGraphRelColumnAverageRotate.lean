/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageAngular
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageSlice

/-! # Commuting a pair of rotations with spatial integration -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {F k : Y → ℝ}

theorem shifted_smooth (c : ContDiff ℝ ∞ k) (y : Y) :
    ContDiff ℝ ∞ (fun x => k (x-y)) :=
  c.comp (contDiff_id.sub contDiff_const)

theorem shifted_deriv (c : ContDiff ℝ ∞ k) (x y : Y) :
    fderiv ℝ (fun x => k (x-y)) x = fderiv ℝ k (x-y) := by
  have j := (c.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const y)
  erw [j.fderiv]
  rfl

theorem shifted_second (c : ContDiff ℝ ∞ k) (x y : Y) :
    fderiv ℝ (fderiv ℝ (fun x => k (x-y))) x =
      fderiv ℝ (fderiv ℝ k) (x-y) := by
  rw [show fderiv ℝ (fun x => k (x-y)) = fun t => fderiv ℝ k (t-y) from
    funext (fun t => shifted_deriv c t y)]
  have j := ((c.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ k)).differentiable
    one_ne_zero _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const y)
  erw [j.fderiv]
  rfl

theorem sweep_first_int (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x v : Y) :
    Integrable (fun y => F y * fderiv ℝ k (x-y) v) := by
  refine sweep_int j (k := fun z => fderiv ℝ k z v)
    ((c.continuous_fderiv (by simp)).clm_apply continuous_const) ?_ x
  apply HasCompactSupport.intro (h.fderiv ℝ).isCompact
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem sweep_second_int (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x v w : Y) :
    Integrable (fun y => F y * fderiv ℝ (fderiv ℝ k) (x-y) v w) := by
  have d := (c.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ k)).continuous_fderiv one_ne_zero
  refine sweep_int j (k := fun z => fderiv ℝ (fderiv ℝ k) z v w)
    ((d.clm_apply continuous_const).clm_apply continuous_const) ?_ x
  apply HasCompactSupport.intro ((h.fderiv ℝ).fderiv ℝ).isCompact
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem rotation_sweep (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x : Y) (i : Fin 3) :
    rotation i (sweep F k) x = ∫ y, F y * rotation i (fun z => k (z-y)) x := by
  simp_rw [rotation,shifted_deriv c,sweep_deriv j c h,sweep]

theorem twice_sweep (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x : Y) (i : Fin 3) :
    Integrable (fun y => F y * rotation i (rotation i (fun z => k (z-y))) x) ∧
    rotation i (rotation i (sweep F k)) x =
      ∫ y, F y * rotation i (rotation i (fun z => k (z-y))) x := by
  have u := sweep_first_int j c h x (fderiv ℝ (tangent i) x (tangent i x))
  have v := sweep_second_int j c h x (tangent i x) (tangent i x)
  simp_rw [rotation_twice (shifted_smooth c _),shifted_deriv c,shifted_second c,mul_add]
  rw [rotation_twice (sweep_smooth j c h),sweep_deriv j c h,sweep_second j c h,
    integral_add u v]
  exact ⟨u.add v,rfl⟩


theorem angular_sweep (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x : Y) :
    Integrable (fun y => F y * angular (fun z => k (z-y)) x) ∧
    angular (sweep F k) x = ∫ y, F y * angular (fun z => k (z-y)) x := by
  have u i := (twice_sweep j c h x i).1
  simp only [angular,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => u i)]
  exact ⟨integrable_finsetSum _ (fun i _ => u i),
    Finset.sum_congr rfl fun i _ => (twice_sweep j c h x i).2⟩

theorem angular_rectangle (a b : ℝ) (x y : Y) :
    angular (fun z => rectangle a b (z-y)) x =
      atCenter a x.1 y.1 * AngleTest.lap (atCenter b x.2) y.2 := by
  rw [angular_eq (shifted_smooth (rectangle_smooth a b) y),center_lap]
  exact lap_scale (bump a (x.1-y.1)) (fun p => bump b (p-y.2)) x.2

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

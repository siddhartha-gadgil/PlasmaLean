/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageSmooth
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationBound

/-! # Angular operators on the normal and momentum space -/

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

open AngleTest

def tangent (i : Fin 3) (x : Y) : Y := (0,axisVelocity i x.2)

def rotation (i : Fin 3) (F : Y → ℝ) (x : Y) :=
  fderiv ℝ F x (tangent i x)

def angular (F : Y → ℝ) (x : Y) := ∑ i, rotation i (rotation i F) x

variable {F k : Y → ℝ}

theorem tangent_smooth (i : Fin 3) : ContDiff ℝ ∞ (tangent i) :=
  contDiff_const.prodMk ((axisVelocity_smooth i).comp contDiff_snd)

theorem rotation_smooth (c : ContDiff ℝ ∞ F) (i : Fin 3) :
    ContDiff ℝ ∞ (rotation i F) :=
  (c.fderiv_right (by simp)).clm_apply (tangent_smooth _)

theorem rotation_eq (c : ContDiff ℝ ∞ F) (i : Fin 3) (x : Y) :
    rotation i F x = rot i (fun p => F (x.1,p)) x.2 := by
  let H (p : Space) : Y := (x.1,p)
  have a := (c.differentiable (by simp) _).hasFDerivAt.comp x.2
    ((hasFDerivAt_const (𝕜:=ℝ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) x.2))
  have g : Differentiable ℝ (F ∘ H) :=
    (c.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  change rotation i F x = rot i (F ∘ H) x.2
  rw [rot_fderiv g]
  erw [a.fderiv]
  rfl

theorem angular_eq (c : ContDiff ℝ ∞ F) (x : Y) :
    angular F x = lap (fun p => F (x.1,p)) x.2 := by
  rw [angular,lap_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [rotation_eq (rotation_smooth c i)]
  simp_rw [rotation_eq c]

theorem rotation_twice (c : ContDiff ℝ ∞ F) (i : Fin 3) (x : Y) :
    rotation i (rotation i F) x =
      fderiv ℝ F x (fderiv ℝ (tangent i) x (tangent i x)) +
      fderiv ℝ (fderiv ℝ F) x (tangent i x) (tangent i x) := by
  have d := ((c.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ F)).differentiable one_ne_zero
    x).hasFDerivAt
  have a := d.clm_apply (((tangent_smooth i).differentiable (by simp) x).hasFDerivAt)
  unfold rotation
  rw [a.fderiv]
  rfl

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

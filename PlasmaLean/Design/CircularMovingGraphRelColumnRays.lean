/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSolution

/-! # Weighted propagation along the three planar Maxwell characteristics -/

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

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T A σ : ℝ} {J : ℝ × ℝ → ℝ} {ψ : ℝ × Space → ℝ}

def projectLine (x : ℝ × Space) := (x.1,x.2 2)

theorem projectLine_cont : Continuous projectLine :=
  continuous_fst.prodMk ((PiLp.continuous_apply 2 _ 2).comp continuous_snd)

def shiftLine (σ : ℝ) : ℝ × Space ≃ᵐ ℝ × Space where
  toFun z := (z.1,z.2+(σ*z.1) • axis)
  invFun z := (z.1,z.2-(σ*z.1) • axis)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × Space => (z.1,z.2+(σ*z.1) • axis))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × Space => (z.1,z.2-(σ*z.1) • axis))
    fun_prop

theorem shift_preserves (σ T : ℝ) :
    MeasurePreserving (⇑(shiftLine σ)) (strip T) (strip T) :=
  (MeasurePreserving.id (volume.restrict (Ioc 0 T))).skew_product
    (g:=fun s x => x+(σ*s) • axis) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun s => (measurePreserving_add_right volume ((σ*s) • axis)).map_eq)

theorem projectLine_shift (σ : ℝ) (t : ℝ) (x : Space) :
    projectLine (shiftLine σ (t,x)) = (t,x 2 + σ*t) := by
  change (t,(x+(σ*t) • axis) 2) = _
  simp [axis,coord]

structure RayWeight (T : ℝ) (ψ : ℝ × Space → ℝ) : Prop where
  cont : Continuous ψ
  compact : HasCompactSupport ψ
  pos : ∀ z, 0 ≤ ψ z
  dec : ∀ σ : ℝ, |σ| ≤ 1 → ∀ x, AntitoneOn
    (fun t => ψ (shiftLine σ (t,x))) (Icc 0 T)

theorem RayWeight.integrable (w : RayWeight T ψ) : Integrable ψ (strip T) := by
  have le : strip T ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  exact (w.cont.integrable_of_hasCompactSupport w.compact).mono_measure le

def weightedRay (ψ : ℝ × Space → ℝ) (J : ℝ × ℝ → ℝ) (x : ℝ × Space) :=
  ‖J (projectLine x)‖ * ψ x

theorem RayWeight.finite (w : RayWeight T ψ) (j : Measurable J) (b : ∃ D,
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖J (t,x)‖ ≤ D) : Integrable (weightedRay ψ J) (strip T) := by
  obtain ⟨D,v⟩ := b
  refine w.integrable.bdd_mul (j.norm.comp projectLine_cont.measurable).aestronglyMeasurable
    (c := D) ?_
  have h : ∀ᵐ x ∂strip T, x.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with x hx
  rw [norm_norm]
  exact v _ (Ioc_subset_Icc_self hx) _

theorem RayWeight.source (w : RayWeight T ψ) (j : Line.Bounded J) :
    Integrable (weightedRay ψ J) (strip T) := by
  obtain ⟨D,v⟩ := j.2
  exact w.finite j.1 ⟨D,fun _ _ _ => v _⟩

theorem RayWeight.response (w : RayWeight T ψ) (j : Line.Bounded J) (σ : ℝ) :
    Integrable (weightedRay ψ (Line.driven σ J)) (strip T) :=
  w.finite (Line.driven_meas σ j.1) (Line.driven_bound σ j T)

theorem ray_pair {f : ℝ × Space → ℝ} (i : Integrable f (strip T)) (σ : ℝ) :
    (∫ z, f z ∂strip T) = ∫ x, ∫ t in Ioc (0:ℝ) T, f (shiftLine σ (t,x)) := by
  rw [← (shift_preserves σ T).integral_comp' f]
  exact integral_prod_symm _ ((shift_preserves σ T).integrable_comp_of_integrable i)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

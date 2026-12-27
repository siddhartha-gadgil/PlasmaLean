/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import PlasmaLean.Design.CircularMovingCompactEquilibrium

/-! # Weak limits of bounded Galerkin families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace


variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Riesz identification lets us take a single weak-* cluster filter for
every test functional, without any separability assumption. -/
theorem weak_cluster (u : ι → X) (F : Filter ι) [F.NeBot] {C : ℝ} (bd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (x : X) (G : Filter ι), G.NeBot ∧ G ≤ F ∧
      ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (u n)) G (𝓝 (f x)) := by
  let R := InnerProductSpace.toDual ℝ X
  let v := fun n => StrongDual.toWeakDual (R (u n))
  have cp := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) C
  obtain ⟨w,_,hw⟩ := cp.exists_mapClusterPt (f := F) (u := v) (by
    apply le_principal_iff.mpr
    rw [Filter.mem_map]
    apply Eventually.of_forall
    intro n
    change R (u n) ∈ Metric.closedBall 0 C
    simpa [Metric.mem_closedBall] using bd n)
  obtain ⟨G,le,lim⟩ := mapClusterPt_iff_ultrafilter.mp hw
  let x := R.symm (WeakDual.toStrongDual w)
  refine ⟨x,G,inferInstance,le,?_⟩
  intro f
  have ev : Continuous (fun h : WeakDual ℝ X => h (R.symm f)) := WeakDual.continuous_eval continuous_id _
  have t := (ev.tendsto w).comp lim
  have e (y : X) : R y (R.symm f) = f y := by
    rw [show R y (R.symm f) = ⟪y,R.symm f⟫ from InnerProductSpace.toDual_apply_apply,real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have ex : w (R.symm f) = f x := by
    rw [← e x,show R x = WeakDual.toStrongDual w from R.apply_symm_apply _]
    rfl
  change Tendsto (fun n => R (u n) (R.symm f)) (G : Filter ι) (𝓝 (w (R.symm f))) at t
  simpa only [e,ex] using t

/-- For two faces retain the original sup norm, by refining the first
component's filter once more for the second component. -/
theorem weak_cluster_prod (u : ι → X × Y) (F : Filter ι) [F.NeBot] {C : ℝ}
    (bd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (x : X × Y) (G : Filter ι), G.NeBot ∧ G ≤ F ∧
      ∀ f : X × Y →L[ℝ] ℝ, Tendsto (fun n => f (u n)) G (𝓝 (f x)) := by
  simp only [Prod.norm_def,max_le_iff] at bd
  obtain ⟨x,G,hg,lg,tx⟩ := weak_cluster (fun n => (u n).1) F (fun n => (bd n).1)
  obtain ⟨y,H,hh,lh,ty⟩ := weak_cluster (fun n => (u n).2) G (fun n => (bd n).2)
  refine ⟨(x,y),H,hh,lh.trans lg,?_⟩
  intro f
  let a := f.comp (ContinuousLinearMap.inl ℝ X Y)
  let b := f.comp (ContinuousLinearMap.inr ℝ X Y)
  have e (z : X × Y) : a z.1 + b z.2 = f z := by
    change f (z.1,0) + f (0,z.2) = _
    rw [← map_add]
    simp
  have lim := ((tx a).mono_left lh).add (ty b)
  rw [← e (x,y)]
  simpa only [e] using lim

end PlasmaLean.Circular.Construction.Flow.Persist

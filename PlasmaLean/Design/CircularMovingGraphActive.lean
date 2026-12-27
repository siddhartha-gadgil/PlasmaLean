/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewEvolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Removing zero-inertia states in the energy completion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

open Set
open scoped RealInnerProductSpace

variable {V Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (j : V →L[ℝ] Y)

abbrev Domain := (LinearMap.ker j.toLinearMap)ᗮ
abbrev Target := (LinearMap.range j.toLinearMap).topologicalClosure

def embed : Domain j →L[ℝ] Target j :=
  (j.comp (Domain j).subtypeL).codRestrict (Target j)
    (fun u => (LinearMap.range j.toLinearMap).le_topologicalClosure ⟨u.val,rfl⟩)

omit [CompleteSpace V] in
theorem injective : Function.Injective (embed j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have a : j x.val = 0 := congrArg Subtype.val h
  exact Subtype.ext (inner_self_eq_zero.mp (x.property _ a))

theorem dense : DenseRange (embed j) := by
  intro y
  rw [closure_subtype]
  change y.val ∈ closure _
  refine closure_mono ?_ (show y.val ∈ closure (range j) from y.property)
  rintro _ ⟨x,rfl⟩
  let K := LinearMap.ker j.toLinearMap
  let : CompleteSpace K := j.isClosed_ker.completeSpace_coe
  let u : Domain j := ⟨x - K.starProjection x,K.sub_starProjection_mem_orthogonal x⟩
  refine ⟨_,⟨u,rfl⟩,?_⟩
  change j (x - K.starProjection x) = j x
  have h : j (K.starProjection x) = 0 := (K.orthogonalProjectionOnto x).property
  rw [map_sub,h,sub_zero]


omit [CompleteSpace V] in
theorem bound : ‖embed j‖ ≤ ‖j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact fun x => j.le_opNorm x.val

def project : V →L[ℝ] Domain j := (Domain j).orthogonalProjectionOnto

theorem same_mass (x : V) : (embed j (project j x)).val = j x := by
  let K := LinearMap.ker j.toLinearMap
  let : CompleteSpace K := j.isClosed_ker.completeSpace_coe
  change j (Kᗮ.starProjection x) = j x
  have h : j (K.starProjection x) = 0 := (K.orthogonalProjectionOnto x).property
  rw [K.starProjection_orthogonal_val,map_sub,h,sub_zero]

omit [CompleteSpace V] in
theorem closest (x : V) (u : Domain j) (h : j x = j u.val) :
    ‖x‖^2 = ‖u‖^2 + ‖x - u.val‖^2 := by
  have z : j (x - u.val) = 0 := by rw [map_sub,h,sub_self]
  have ort : ⟪x-u.val,u.val⟫ = 0 := u.property _ z
  have a := norm_add_sq_real (x-u.val) u.val
  rw [sub_add_cancel,ort] at a
  change ‖x‖^2 = ‖u.val‖^2 + _
  linarith


theorem project_dense {X : Type} (i : X → V) (d : DenseRange i) :
    DenseRange (project j ∘ i) := by
  have s : Function.Surjective (project j) := fun x =>
    ⟨x.val,(Domain j).orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  exact s.denseRange.comp d (project j).continuous

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistSpeed
public import Mathlib.Analysis.ODE.Gronwall

/-! # A canonical endpoint for regular section paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real

def Path (B : Space → Space) (T : ℝ) (z : Plane) (y : ℝ → Plane) : Prop :=
  y 0 = z ∧ ∀ t ∈ Icc (-T) T, HasDerivAt y (speedOf B t (y t)) t ∧
    ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) (t,y t)

def back (B : Space → Space) (T : ℝ) (z : Plane) : Plane := by
  classical
  exact if h : ∃ y, Path B T z y then h.choose T else 0

variable {B : Space → Space} {T : ℝ} {z : Plane} {y : ℝ → Plane}

theorem Path.back_eq (h : Path B T z y) (pt : 0 ≤ T) : back B T z = y T := by
  have ex : ∃ f, Path B T z f := ⟨y,h⟩
  rw [back,dite_eq_left ex]
  let f := ex.choose
  have k : Path B T z f := ex.choose_spec
  let I := Icc (0:ℝ) T
  have sub : I ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr pt) le_rfl
  have cf : ContinuousOn f I := fun t ht =>
    (k.2 t (sub ht)).1.continuousAt.continuousWithinAt
  have cy : ContinuousOn y I := fun t ht =>
    (h.2 t (sub ht)).1.continuousAt.continuousWithinAt
  let K := ((fun t => (t,f t)) '' I) ∪ ((fun t => (t,y t)) '' I)
  have ck : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk cf)).union
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk cy))
  have sm : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) p := by
    rintro p (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (k.2 t (sub ht)).2
    · exact (h.2 t (sub ht)).2
  have ll : LocallyLipschitzOn K (Function.uncurry (speedOf B)) := by
    intro p hp
    obtain ⟨L,U,hu,lip⟩ := (sm p hp).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hu,lip⟩
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ck ll
  have slice (t : ℝ) : LipschitzOnWith L (speedOf B t) {x | (t,x) ∈ K} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx a ha
    simpa [Prod.dist_eq] using lip.dist_le_mul (x := (t,x)) (y := (t,a)) hx ha
  exact ODE_solution_unique_of_mem_Icc_right (v := speedOf B) (s := fun t => {x | (t,x) ∈ K})
    (fun t _ => slice t) cf
    (fun t ht => (k.2 t (sub (Ico_subset_Icc_self ht))).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) cy
    (fun t ht => (h.2 t (sub (Ico_subset_Icc_self ht))).1.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    (k.1.trans h.1.symm) (right_mem_Icc.mpr pt)

end PlasmaLean.Circular.Construction.Flow.Persist

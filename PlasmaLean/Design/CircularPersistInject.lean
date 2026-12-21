/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistJoint

/-! # Injectivity of regular vacuum returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real Vacuum

theorem back_injective {V : Set Space} {B : Space → Space} {T : ℝ} {x y : Plane}
    (pt : 0 ≤ T) (vac : VacuumField V B) (tx : Travels V B T x) (ty : Travels V B T y)
    (e : back B T x = back B T y) : x = y := by
  have path {a : Plane} (u : Travels V B T a) : ∃ f, Path B T a f := by
    obtain ⟨f,f0,_,sol⟩ := u
    refine ⟨f,f0,?_⟩
    intro t ht
    obtain ⟨d,m,p⟩ := sol t ht
    exact ⟨d,speed_smooth ((vac.contDiffOn.contDiffAt
      (vac.isOpen.mem_nhds m)).of_le (by norm_num)) p⟩
  obtain ⟨f,k⟩ := path tx
  obtain ⟨y,h⟩ := path ty
  rw [k.back_eq pt,h.back_eq pt] at e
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
  have eq : f 0 = y 0 := ODE_solution_unique_of_mem_Icc_left (v := speedOf B) (s := fun t => {x | (t,x) ∈ K})
    (fun t _ => slice t) cf
    (fun t ht => (k.2 t (sub (Ioc_subset_Icc_self ht))).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ioc_subset_Icc_self ht,rfl⟩) cy
    (fun t ht => (h.2 t (sub (Ioc_subset_Icc_self ht))).1.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ioc_subset_Icc_self ht,rfl⟩)
    e (left_mem_Icc.mpr pt)
  exact k.1.symm.trans (eq.trans h.1)

end PlasmaLean.Circular.Construction.Flow.Persist

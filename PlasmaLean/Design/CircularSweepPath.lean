/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixOrdered

/-! # Canonical paths on the full angular turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real Vacuum Axis


open Classical in
def track (B : Space → Space) (z : Plane) : ℝ → Plane :=
  if h : ∃ y, Path B (2*π) z y then h.choose else 0

variable {V : Set Space} {B : Space → Space} {x z : Plane}

theorem path_compare {f y : ℝ → Plane} {a b : ℝ} (lt : a ≤ b)
    (k : ∀ t ∈ Icc a b, HasDerivAt f (speedOf B t (f t)) t ∧
      ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) (t,f t))
    (h : ∀ t ∈ Icc a b, HasDerivAt y (speedOf B t (y t)) t ∧
      ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) (t,y t)) :
    f a = y a ↔ f b = y b := by
  let I := Icc a b
  have cf : ContinuousOn f I := fun t ht =>
    (k t ht).1.continuousAt.continuousWithinAt
  have cy : ContinuousOn y I := fun t ht =>
    (h t ht).1.continuousAt.continuousWithinAt
  let K := ((fun t => (t,f t)) '' I) ∪ ((fun t => (t,y t)) '' I)
  have ck : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk cf)).union
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk cy))
  have sm : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) p := by
    rintro p (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (k t ht).2
    · exact (h t ht).2
  have ll : LocallyLipschitzOn K (Function.uncurry (speedOf B)) := by
    intro p hp
    obtain ⟨L,U,hu,lip⟩ := (sm p hp).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hu,lip⟩
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ck ll
  have slice (t : ℝ) : LipschitzOnWith L (speedOf B t) {x | (t,x) ∈ K} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx a ha
    simpa [Prod.dist_eq] using lip.dist_le_mul (x := (t,x)) (y := (t,a)) hx ha
  constructor
  · intro e
    exact ODE_solution_unique_of_mem_Icc_right (v := speedOf B) (s := fun t => {x | (t,x) ∈ K})
      (fun t _ => slice t) cf
      (fun t ht => (k t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) cy
      (fun t ht => (h t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩)
      e (right_mem_Icc.mpr lt)
  · intro e
    exact ODE_solution_unique_of_mem_Icc_left (v := speedOf B) (s := fun t => {x | (t,x) ∈ K})
      (fun t _ => slice t) cf
      (fun t ht => (k t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => Or.inl ⟨t,Ioc_subset_Icc_self ht,rfl⟩) cy
      (fun t ht => (h t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => Or.inr ⟨t,Ioc_subset_Icc_self ht,rfl⟩)
      e (left_mem_Icc.mpr lt)

theorem Path.compare {f y : ℝ → Plane} (k : Path B (2*π) x f)
    (h : Path B (2*π) z y) {a b : ℝ} (ha : a ∈ Icc (-(2*π)) (2*π))
    (hb : b ∈ Icc (-(2*π)) (2*π)) (lt : a ≤ b) : f a = y a ↔ f b = y b := by
  have sub : Icc a b ⊆ Icc (-(2*π)) (2*π) := Icc_subset_Icc ha.1 hb.2
  exact path_compare lt (fun t ht => k.2 t (sub ht)) (fun t ht => h.2 t (sub ht))

private theorem chosen_path {y : ℝ → Plane} (h : Path B (2*π) z y) :
    Path B (2*π) z (track B z) := by
  have ex : ∃ f, Path B (2*π) z f := ⟨y,h⟩
  rw [track,dite_eq_left ex]
  exact ex.choose_spec

theorem track_eq {y : ℝ → Plane} (h : Path B (2*π) z y) :
    EqOn (track B z) y (Icc (-(2*π)) (2*π)) := by
  intro t ht
  have hz : (0:ℝ) ∈ Icc (-(2*π)) (2*π) := ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩
  have k := chosen_path h
  have e := k.1.trans h.1.symm
  rcases le_total 0 t with s|s
  · exact (k.compare h hz ht s).mp e
  · exact (k.compare h ht hz s).mpr e

theorem travel_path {f : ℝ → Plane} (vac : VacuumField V B) (f0 : f 0 = z)
    (sol : ∀ t ∈ Icc (-(2*π)) (2*π), HasDerivAt f (speedOf B t (f t)) t ∧
      point (t,f t) ∈ V ∧ 0 < angular t (B (point (t,f t)))) :
    Path B (2*π) z f := by
  refine ⟨f0,?_⟩
  intro t ht
  obtain ⟨d,m,p⟩ := sol t ht
  exact ⟨d,speed_smooth ((vac.contDiffOn.contDiffAt
    (vac.isOpen.mem_nhds m)).of_le (by norm_num)) p⟩

theorem track_path (vac : VacuumField V B) (tx : Travels V B (2*π) z) :
    Path B (2*π) z (track B z) := by
  obtain ⟨f,f0,_,sol⟩ := tx
  exact chosen_path (travel_path vac f0 sol)

theorem track_solution (vac : VacuumField V B) (tx : Travels V B (2*π) z)
    (t : ℝ) (ht : t ∈ Icc (-(2*π)) (2*π)) :
    HasDerivAt (track B z) (speedOf B t (track B z t)) t ∧ point (t,track B z t) ∈ V ∧
    0 < angular t (B (point (t,track B z t))) := by
  refine ⟨((track_path vac tx).2 t ht).1,?_⟩
  obtain ⟨f,f0,_,sol⟩ := tx
  rw [track_eq (travel_path vac f0 sol) ht]
  exact (sol t ht).2

theorem track_injective {y : Plane} (vac : VacuumField V B) (tx : Travels V B (2*π) x)
    (ty : Travels V B (2*π) y) {t : ℝ} (ht : t ∈ Icc (-(2*π)) (2*π))
    (e : track B x t = track B y t) : x = y := by
  have k := track_path vac tx
  have h := track_path vac ty
  have hz : (0:ℝ) ∈ Icc (-(2*π)) (2*π) := ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩
  refine k.1.symm.trans (Eq.trans ?_ h.1)
  rcases le_total 0 t with s|s
  · exact (k.compare h hz ht s).mpr e
  · exact (k.compare h ht hz s).mp e

end PlasmaLean.Circular.Construction.Flow.Persist

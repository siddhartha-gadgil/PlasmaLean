/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneSequence

/-! # Identification of a weak limit away from the initial interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


/-- From a separate null set in a ball about every eligible center
to a single null set at the chosen time. -/
theorem ae_local {P : Space → Prop} {U : Set Space}
    (b : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ᵐ y ∂volume.restrict (ball x r), P y) :
    ∀ᵐ x ∂volume, x ∈ U → P x := by
  choose r p h using fun x : U => b x x.property
  let V (x : U) := ball (x : Space) (r x)
  obtain ⟨s,c,e⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun _ => isOpen_ball)
  have g : ∀ᵐ x ∂volume, ∀ i ∈ s, x ∈ V i → P x :=
    (ae_ball_iff c).mpr (fun i _ => (ae_restrict_iff' measurableSet_ball).mp (h i))
  filter_upwards [g] with x hx
  intro m
  have k : x ∈ ⋃ i ∈ s, V i := by
    rw [e]
    exact mem_iUnion.mpr ⟨⟨x,m⟩,mem_ball_self (p _)⟩
  obtain ⟨i,j⟩ := mem_iUnion.mp k
  obtain ⟨d,l⟩ := mem_iUnion.mp j
  exact hx i d l

variable {a : Space} {D A : Set Space} {R T : ℝ}

theorem clearance (h : a ∉ cthickening T D) :
    ∃ R, T < R ∧ Disjoint (ball a R) D := by
  obtain ⟨R,_,r,s⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_of_not_ge (mt mem_cthickening_iff.mpr h))
  refine ⟨R,lt_of_not_ge (fun d => r.not_ge (ENNReal.ofReal_le_ofReal d)),?_⟩
  refine Set.disjoint_left.mpr fun x m n => ?_
  have l := infEDist_le_edist_of_mem (x := a) n
  rw [edist_dist] at l
  exact s.not_ge (l.trans (ENNReal.ofReal_le_ofReal (mem_ball'.mp m).le))

theorem sides (d : Disjoint (ball a R) (frontier A)) :
    ball a R ⊆ A ∨ ball a R ⊆ Aᶜ := by
  have s : ball a R ⊆ interior A ∪ (closure A)ᶜ := by
    intro x h
    by_cases m : x ∈ interior A
    · exact Or.inl m
    exact Or.inr (fun l => Set.disjoint_left.mp d h ⟨l,m⟩)
  by_cases m : (ball a R ∩ interior A).Nonempty
  · have n : ¬ (ball a R ∩ (closure A)ᶜ).Nonempty := by
      intro p
      obtain ⟨x,_,l,k⟩ := isPreconnected_ball _ _ isOpen_interior
        isClosed_closure.isOpen_compl s m p
      exact k (subset_closure (interior_subset l))
    refine Or.inl fun x h => ?_
    exact interior_subset ((s h).resolve_right (fun l => n ⟨x,h,l⟩))
  exact Or.inr fun x h l => ((s h).resolve_left (fun k => m ⟨x,h,k⟩)) (subset_closure l)

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone

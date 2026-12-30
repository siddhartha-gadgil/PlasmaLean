/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceClock
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitRecent

/-! # Contact over the active lifetime and over the extended record -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

variable {U : Set Space} {ℓ : ℝ}

def hit (A : Set Space) := {z : Book | ∃ t ∈ I, particlePosition z t ∈ A}

theorem active (p : Process D y i P) :
    ∀ᵐ z ∂P, particlePosition z '' Icc (z first).1 (z last).1 = particlePosition z '' I := by
  filter_upwards [p.histories] with z u
  have b := (u.2.2.2.2.2.1 0 (by norm_num [I])).1
  have c := (u.2.2.2.2.2.1 10 (by norm_num [I])).1
  have e := u.2.1 first
  have l := u.2.1 last
  rw [instant_first] at e
  rw [instant_last] at l
  rw [e] at b
  rw [l] at c
  refine Set.Subset.antisymm (image_mono (Icc_subset_Icc b.1 c.2)) ?_
  rintro _ ⟨t,ht,rfl⟩
  by_cases s : (z first).1 ≤ t
  · by_cases r : t ≤ (z last).1
    · exact ⟨t,⟨s,r⟩,rfl⟩
    refine ⟨(z last).1,⟨u.2.2.1,le_rfl⟩,?_⟩
    rw [particlePosition,particlePosition,u.2.2.2.2.1 _ ⟨le_rfl,c.2⟩,
      u.2.2.2.2.1 _ ⟨le_of_not_ge r,ht.2⟩]
  refine ⟨(z first).1,⟨le_rfl,u.2.2.1⟩,?_⟩
  rw [particlePosition,particlePosition,u.2.2.2.1 _ ⟨b.1,le_rfl⟩,
    u.2.2.2.1 _ ⟨ht.1,le_of_not_ge s⟩]

theorem reached (p : Process D y i P) (l : 0 < ℓ) (U : Set Space) :
    reaching U ℓ =ᵐ[P] hit (Gross.region U ℓ) := by
  filter_upwards [active p] with z a
  constructor
  · rintro ⟨t,g,h⟩
    obtain ⟨r,j,e⟩ := (a ▸ (show particlePosition z t ∈ particlePosition z ''
        Icc (z first).1 (z last).1 from ⟨t,g,rfl⟩) :
        particlePosition z t ∈ particlePosition z '' I)
    exact ⟨r,j,trace ℓ z t,h,by simp only [e,trace,smul_inv_smul₀ l.ne']⟩
  rintro ⟨t,g,w,h,u⟩
  obtain ⟨r,j,e⟩ := (a.symm ▸ (show particlePosition z t ∈ particlePosition z '' I
    from ⟨t,g,rfl⟩) : particlePosition z t ∈ particlePosition z '' Icc (z first).1 (z last).1)
  refine ⟨r,j,?_⟩
  rwa [trace,e,← u,inv_smul_smul₀ l.ne']

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

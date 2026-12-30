/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideShrink

/-! # Consistent sign on an open two-sided surface with a smooth height -/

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

variable {B : Space → Space}

namespace Patch

variable {U T : Set Space} {k : Collar B}

theorem signs (P : Patch k U) (ck : Smooth k) (on : U ⊆ k.sheet)
    (o : IsOpen T) (bd : frontier T = U) (ext : U ⊆ closure (closure T)ᶜ)
    (flat : ∀ x ∈ U, ∃ g : Flat, x ∈ g.source ∧ ∀ y ∈ g.source, y ∈ U ↔ (g y).2 = 0) :
    ∃ R : Patch k U, PairedSide R T := by
  obtain ⟨r,_,h⟩ := P.near
  have n : ∀ᶠ y in 𝓝 P.origin, P.m.localize k.h y = 0 → y ∈ U :=
    mem_of_superset P.around fun y m => h y (self_subset_cthickening _ m)
  have u : P.origin ∈ U := n.self_of_nhds P.zero
  obtain ⟨g,m,f⟩ := flat _ u
  have a (x : Space) (i : x ∈ U) : P.m.localize k.h x = 0 := by
    obtain ⟨i,j⟩ := on i
    have l : x ∈ k.strip (k.δ/2) :=
      ⟨subset_closure i,by rw [j,abs_zero]; exact (half_pos k.positive).le⟩
    exact (P.m.inside k.h l).eq_of_nhds.trans j
  have c : P.origin ∈ closure T := (bd.symm.subset u).1
  obtain ⟨V,p,e⟩ := compare f m o bd c (ext u)
    (P.m.regular ck.level).continuous P.zero P.regular a n
  exact P.shrink bd p e

end Patch

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

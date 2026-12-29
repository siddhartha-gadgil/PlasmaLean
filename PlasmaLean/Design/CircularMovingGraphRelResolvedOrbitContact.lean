/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMotion

/-! # A contact cannot be reached by entering through the collar edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit

namespace Collar

variable {B : Space → Space} (k : Collar B)
variable {x v p : Space} {ℓ Q P V T a b t : ℝ}


variable {k} {X M Y : ℝ → Space}

theorem Flight.continuous (r : k.Flight ℓ Q P V X M Y a b) :
    ContinuousOn X (Icc a b) :=
  fun t i => (r.position t i).continuousWithinAt

theorem Flight.inside (r : k.Flight ℓ Q P V X M Y a b)
    (dt : b-a ≤ T) (small : k.width ℓ Q P V T < k.δ)
    (hit : k.Zero (X b)) : MapsTo X (Icc a b) k.Ω := by
  intro t ht
  by_contra bad
  let s := (Icc a b).domRestrict X ⁻¹' k.Ωᶜ
  have closed : IsClosed s :=
    k.domain.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.mp r.continuous)
  obtain ⟨⟨z,i⟩,h,max⟩ := closed.isCompact.exists_isMaxOn
    ⟨⟨t,ht⟩,bad⟩ (continuous_subtypeVal (p:=fun t => t ∈ Icc a b)).continuousOn
  change X z ∉ k.Ω at h
  have zlt : z < b := i.2.lt_of_ne fun e => h (by rw [e]; exact hit.1)
  have j : Ioc z b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc i.1 le_rfl)
  have inb : MapsTo X (Ioc z b) k.Ω := by
    intro u hu
    by_contra b
    exact hu.1.not_ge (max (a:=⟨u,j hu⟩) b)
  have n : z ∈ closure (Ioc z b) := by rw [closure_Ioc zlt.ne]; exact left_mem_Icc.mpr i.2
  have c := (r.continuous z i).mono j
  have kx : X z ∈ closure k.Ω :=
    closure_mono inb.image_subset (c.mem_closure_image n)
  have mh := (k.continuous _ kx).abs.comp c (inb.mono_right subset_closure)

  have sup : (fun u => |k.h (X u)|) '' Ioc z b ⊆ Iic (k.width ℓ Q P V T) := by
    rintro _ ⟨u,l,rfl⟩
    have sub : Icc u b ⊆ Ioc z b :=
      fun _ e => ⟨l.1.trans_le e.1,e.2⟩
    exact r.bound (sub.trans j) (inb.mono_left sub) l.2
      ((sub_le_sub_left (j l).1 b).trans dt) hit.2
  have low : k.δ ≤ |k.h (X z)| :=
    k.edge _ ⟨kx,fun j => h (interior_subset j)⟩
  have up : |k.h (X z)| ≤ k.width ℓ Q P V T :=
    closure_minimal sup isClosed_Iic (mh.mem_closure_image n)
  exact small.not_ge (low.trans up)

/-- Every point of an active trajectory up to a contact already lies
in the narrow magnetic strip. There is no restriction on travel time
except the explicit small-width test. -/
theorem Flight.contact (r : k.Flight ℓ Q P V X M Y a b)
    (dt : b-a ≤ T) (small : k.width ℓ Q P V T < k.δ)
    (hit : k.Zero (X b)) : MapsTo X (Icc a b) (k.strip (k.width ℓ Q P V T)) := by
  intro u hu
  have g := r.inside dt small hit
  have j := Icc_subset_Icc hu.1 (le_refl b)
  exact ⟨subset_closure (g hu),r.bound j (g.mono_left j) hu.2
    ((sub_le_sub_left hu.1 b).trans dt) hit.2⟩

end Collar

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

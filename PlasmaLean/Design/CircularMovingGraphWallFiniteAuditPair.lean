/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditCost

/-! # Simultaneous disjoint normal collars, fixed before either height -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- A choice of the two disjoint closed supporting bands, including their cutoff functions. -/
structure Collars (Ψ : Space ≃ₜ Space) (i o : CurvedFace) (W : Set Space) where
  first : Collar Ψ i
  second : Collar Ψ o
  disjoint : Disjoint first.band second.band
  inside : first.band ∪ second.band ⊆ W

/-- The two corrected sheets are disjoint compact subsets of the wall interior. -/
private theorem surfaces (u : WallData v H μ p q b i o U J D W Ψ C) :
    range (movedPoint Ψ i) ⊆ W ∧ range (movedPoint Ψ o) ⊆ W ∧
      Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
  have hi : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq u.ref.oi]
    exact subset_union_right
  have ho : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq u.ref.oo]
    exact subset_union_right
  have k (x : Space) (hx : x ∈ closure (core o.R o.z)) : Ψ x ∈ W := by
    exact u.keep ▸ mem_image_of_mem Ψ (u.wall.gap hx)
  refine ⟨?_,?_,disjoint_left.mpr ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact k _ (subset_closure (u.ref.nest (hi (mem_range_self x))))
  · rintro _ ⟨x,rfl⟩
    exact k _ (ho (mem_range_self x))
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have h := u.ref.nest (hi (mem_range_self x))
  rw [← Ψ.injective hy] at h
  exact pathComponentIn_subset h (mem_range_self _)

/-- Choose both cutoffs by normal separation, independently of the heights. -/
theorem collars (u : WallData v H μ p q b i o U J D W Ψ C) :
    Nonempty (Collars Ψ i o W) := by
  obtain ⟨hi,ho,sep⟩ := surfaces u
  obtain ⟨P,Q,pP,pQ,hP,hQ,dis⟩ := normal_separation (compact_surface Ψ i).isClosed
    (compact_surface Ψ o).isClosed sep
  obtain ⟨I,hI⟩ := collar u.reg i (u.wall.op.inter pP) (subset_inter hi hP)
  obtain ⟨O,hO⟩ := collar u.reg o (u.wall.op.inter pQ) (subset_inter ho hQ)
  exact ⟨⟨I,O,dis.mono (fun _ hx => (hI hx).2) (fun _ hx => (hO hx).2),
    union_subset (fun _ hx => (hI hx).1) (fun _ hx => (hO hx).1)⟩⟩

namespace Collars

variable (t : Collars Ψ i o W)

/-- Fixed simultaneous displacement, linear in the two heights. -/
def lift : Label × Label →ₗ[ℝ] (Space → Space) :=
  t.first.lift.coprod t.second.lift

/-- On the inner normal band only the first height enters. -/
theorem inner (hf : Periodic f) (hg : Periodic g) {r : ℝ}
    (hr : |r| ≤ t.first.window.rOut) (z : Plane) :
    t.lift (f,g) (tube Ψ i (r,z)) = f z • (t.first.window r • movedNormal Ψ i z) := by
  change t.first.lift f _ + t.second.lift g _ = _
  rw [t.second.outside hg (disjoint_left.mp t.disjoint (t.first.ray_mem hr z)),add_zero]
  exact t.first.evaluate hf _ (hr.trans_lt t.first.small)

/-- On the outer normal band only the second height enters. -/
theorem outer (hf : Periodic f) (hg : Periodic g) {r : ℝ}
    (hr : |r| ≤ t.second.window.rOut) (z : Plane) :
    t.lift (f,g) (tube Ψ o (r,z)) = g z • (t.second.window r • movedNormal Ψ o z) := by
  change t.first.lift f _ + t.second.lift g _ = _
  rw [t.first.outside hf (disjoint_left.mp t.disjoint.symm (t.second.ray_mem hr z)),zero_add]
  exact t.second.evaluate hg _ (hr.trans_lt t.second.small)

/-- The lift vanishes outside the selected collars. -/
theorem outside (hf : Periodic f) (hg : Periodic g) {x : Space}
    (hx : x ∉ t.first.band ∪ t.second.band) : t.lift (f,g) x = 0 := by
  change t.first.lift f x + t.second.lift g x = _
  rw [t.first.outside hf (fun k => hx (.inl k)), t.second.outside hg (fun k => hx (.inr k)),
    add_zero]

end Collars

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

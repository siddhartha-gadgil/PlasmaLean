/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewWindow

/-! # The two fixed cutoffs determine the graph displacement -/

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

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {W : Set Space} {f g : Label}

/-- A choice of the two disjoint closed supporting bands, including their cutoff functions. -/
structure Collars (Ψ : Space ≃ₜ Space) (i o : CurvedFace) (W : Set Space) where
  first : Collar Ψ i
  second : Collar Ψ o
  disjoint : Disjoint first.band second.band
  inside : first.band ∪ second.band ⊆ W

/-- Install any two smooth windows on the fixed normal bands.
The geometry was determined before choosing these functions. -/
def Bands.choose (a : Bands Ψ i o W) (χ ψ : ℝ → ℝ)
    (w : Window a.first.width χ) (z : Window a.second.width ψ) :
    Collars Ψ i o W :=
  ⟨⟨a.first,χ,w⟩,⟨a.second,ψ,z⟩,a.disjoint,a.inside⟩

namespace Collars

variable (t : Collars Ψ i o W)

/-- Fixed simultaneous displacement, linear in the two heights. -/
def lift : Label × Label →ₗ[ℝ] (Space → Space) :=
  t.first.lift.coprod t.second.lift

/-- On the inner normal band only the first height enters. -/
theorem inner (hf : Periodic f) (hg : Periodic g) {r : ℝ}
    (hr : |r| ≤ t.first.width) (z : Plane) :
    t.lift (f,g) (tube Ψ i (r,z)) = f z • (t.first.window r • movedNormal Ψ i z) := by
  change t.first.lift f _ + t.second.lift g _ = _
  rw [t.second.outside hg (disjoint_left.mp t.disjoint (t.first.ray_mem hr z)),add_zero]
  exact t.first.evaluate hf _ hr

/-- On the outer normal band only the second height enters. -/
theorem outer (hf : Periodic f) (hg : Periodic g) {r : ℝ}
    (hr : |r| ≤ t.second.width) (z : Plane) :
    t.lift (f,g) (tube Ψ o (r,z)) = g z • (t.second.window r • movedNormal Ψ o z) := by
  change t.first.lift f _ + t.second.lift g _ = _
  rw [t.first.outside hf (disjoint_left.mp t.disjoint.symm (t.second.ray_mem hr z)),zero_add]
  exact t.second.evaluate hg _ hr

/-- The lift vanishes outside the selected collars. -/
theorem outside (hf : Periodic f) (hg : Periodic g) {x : Space}
    (hx : x ∉ t.first.band ∪ t.second.band) : t.lift (f,g) x = 0 := by
  change t.first.lift f x + t.second.lift g x = _
  rw [t.first.outside hf (fun k => hx (.inl k)), t.second.outside hg (fun k => hx (.inr k)),
    add_zero]

end Collars

namespace Bands

variable (a : Bands Ψ i o W) (χ ψ : ℝ → ℝ)
    (w : Window a.first.width χ) (z : Window a.second.width ψ)

/-- The exact prescribed formula, including the closed rims and the zero
extension to the complement, for every pair of periodic labels. -/
theorem formula (hf : Periodic f) (hg : Periodic g) :
    let V := (a.choose χ ψ w z).lift (f,g)
    (∀ r : ℝ, |r| ≤ a.first.width → ∀ p, V (tube Ψ i (r,p)) = χ r • (f p • movedNormal Ψ i p)) ∧
    (∀ r : ℝ, |r| ≤ a.second.width → ∀ p, V (tube Ψ o (r,p)) = ψ r • (g p • movedNormal Ψ o p)) ∧
    ∀ x ∉ a.first.band ∪ a.second.band, V x = 0 := by
  let t := a.choose χ ψ w z
  refine ⟨fun r hr p => ?_,fun r hr p => ?_,fun _ hx => t.outside hf hg hx⟩
  · exact (t.inner hf hg hr p).trans (smul_comm _ _ _)
  · exact (t.outer hf hg hr p).trans (smul_comm _ _ _)

end Bands

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

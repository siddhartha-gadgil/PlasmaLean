/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Normed.Module.FilledHull

public import PlasmaLean.Design.CircularMovingGraphSolidTurn

/-! # Intrinsic disks of the moving meridian -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Plane homeomorphisms preserve boundedness by compactness of bounded closures. -/
theorem proper_image (A : ℂ ≃ₜ ℂ) (S : Set ℂ) :
    Bornology.IsBounded (A '' S) ↔ Bornology.IsBounded S := by
  constructor
  · intro h
    have e := (h.isCompact_closure.image A.symm.continuous).isBounded
    apply e.subset
    intro x hx
    exact ⟨A x,subset_closure (mem_image_of_mem _ hx),A.symm_apply_apply x⟩
  exact fun h => (h.isCompact_closure.image A.continuous).isBounded.subset (image_mono subset_closure)

/-- The image of the closed disk is determined by its boundary curve. -/
theorem filled (A : ℂ ≃ₜ ℂ) :
    A '' Disk = TauCeti.filledHull (A '' sphere 0 1) := by
  rw [← A.image_filledHull (proper_image A), TauCeti.filledHull_sphere _ zero_le_one]

/-- The meridian stays in the positive half-plane up to and including its boundary. -/
theorem positive (A : ℂ ≃ₜ ℂ) (h : ∀ a, 0 < (A (Circle.exp a)).re) :
    ∀ x ∈ Disk, 0 < (A x).re := by
  let K := A '' sphere 0 1
  have cp : IsCompact K := (isCompact_sphere _ _).image A.continuous
  have ne : K.Nonempty := ⟨A 1,mem_image_of_mem _ (by simp)⟩
  obtain ⟨y,hy,lo⟩ := cp.exists_isMinOn ne Complex.continuous_re.continuousOn
  have pos : 0 < y.re := by
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨a,ha⟩ := Circle.exp_surjective (⟨v,hv⟩:Circle)
    rw [← show (Circle.exp a : ℂ) = v from congrArg Subtype.val ha]
    exact h a
  have sub : K ⊆ {w : ℂ | y.re ≤ w.re} := fun _ hx => lo hx
  have k := closedConvexHull_min sub (convex_halfSpace_ge Complex.reLm.isLinear y.re)
    (isClosed_le continuous_const Complex.continuous_re)
  intro x hx
  have f : A x ∈ TauCeti.filledHull K := (filled A) ▸ (mem_image_of_mem A hx)
  exact pos.trans_le (k (TauCeti.filledHull_subset_closedConvexHull ne f))

/-- A plane map fixing the circle also preserves its disk. -/
theorem disk_fixed (A : ℂ ≃ₜ ℂ) (h : ∀ u : Circle, A u = u) : A '' Disk = Disk := by
  have hs : A '' sphere 0 1 = sphere (0:ℂ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rwa [show A x = x from h ⟨x,hx⟩]
    exact fun x hx => ⟨x,hx,h ⟨x,hx⟩⟩
  rw [filled,hs,TauCeti.filledHull_sphere _ zero_le_one]

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

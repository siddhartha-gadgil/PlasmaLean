/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPlasma

/-! # Comparison of plasma periods along the straight interpolation -/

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

variable {B V X Y Z : Space → Space} {Φ χ : Space ≃ₜ Space} {D W K : Set Space}


/-- Identical final regions and a straight interpolation staying in that region. -/
structure FixedRegion (D : Set Space) (Φ χ : Space ≃ₜ Space) : Prop where
  image : Φ '' D = χ '' D
  stays : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, Relative.blend Φ χ (t,x) ∈ Φ '' D

/-- Agreement on one torus fixes the image of its core. -/
theorem inner_fixed {R S : ℝ → ℝ → ℝ} (w : Relative.Small W Φ) (z : Relative.Small W χ)
    (e : EqOn Φ χ (range (torusMap R S))) : FixedRegion (core R S) Φ χ := by
  refine ⟨Relative.cell w z e,?_⟩
  intro t ht x hx
  rw [Φ.image_eq_preimage_symm,mem_preimage]
  exact (Relative.component w z e ht).mpr hx

/-- A difference of two fixed regions stays fixed as well. -/
theorem FixedRegion.diff (b : FixedRegion D Φ χ) (w : Relative.Small W Φ) (z : Relative.Small W χ)
    {R S : ℝ → ℝ → ℝ} (e : EqOn Φ χ (range (torusMap R S))) :
    FixedRegion (D \ core R S) Φ χ := by
  constructor
  · rw [image_sdiff Φ.injective,image_sdiff χ.injective,b.image,Relative.cell w z e]
  intro t ht x hx
  rw [image_sdiff Φ.injective]
  refine ⟨b.stays t ht x hx.1,?_⟩
  rw [Φ.image_eq_preimage_symm,mem_preimage]
  exact fun he => hx.2 ((Relative.component w z e ht).mp he)

/-- All plasma pairings agree, even for tests closed only in the region. -/
theorem plasma_moments (w : Relative.Small W Φ) (z : Relative.Small W χ) (b : FixedRegion D Φ χ)
    (s : Side D B) (no : NoThrough D K B) (test : PlasmaTest (Φ '' D) Y) :
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
    (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫) := by
  obtain ⟨Ω,g,r,k⟩ := test.1
  obtain ⟨L,a,_,ha⟩ := cut_regular (moved_compact Φ s.cp) g r (by norm_num) k
  obtain ⟨Ω',g',r',k'⟩ := s.ext
  obtain ⟨X,p,_,hb⟩ := cut_regular s.cp g' r' (by norm_num) k'
  have l : EqOn L Y (Φ '' D) := fun x hx => (ha x (subset_closure hx)).eq_of_nhds
  have d : EqOn X B D := fun x hx => (hb x (subset_closure hx)).eq_of_nhds
  have c : ContDiff ℝ 2 (Relative.blend Φ χ) := by
    obtain ⟨_,c,_⟩ := w
    obtain ⟨_,i,_⟩ := z
    exact Relative.smooth c i
  have f := MaterialPath.invariant s no c a p d (by
    intro t ht x hx
    rw [fieldCurl,(ha _ (subset_closure (b.stays t ht x hx))).fderiv_eq]
    exact test.2 _ (b.stays t ht x hx))
  rw [← Endpoint.slice c,← Endpoint.slice c] at f
  have e : Endpoint.period D L X Φ = Endpoint.period D L X χ := by
    simpa only [Relative.start,Relative.finish] using f.symm
  have j := Relative.pushed s.md w l d
  rw [b.image] at l
  exact j.trans (e.trans (Relative.pushed s.md z l d).symm)

/-- The two charts select the same physical plasma fields. -/
theorem plasma_allowed (w : Relative.Small W Φ) (z : Relative.Small W χ) (b : FixedRegion D Φ χ)
    (s : Side D B) (no : NoThrough D K B) :
    PlasmaAllowed D Φ B Y ↔ PlasmaAllowed D χ B Y := by
  have same (A) (ha : PlasmaTest (Φ '' D) A) :=
    plasma_moments w z b s no ha
  unfold PlasmaAllowed
  rw [b.image] at same ⊢
  exact ⟨fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t)⟩,
    fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t).symm⟩⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

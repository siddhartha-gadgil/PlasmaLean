/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyMeasure

/-! # The device determines both Hausdorff speeds and rules out rigid sheet motion -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}


/-- Quantities measured on images in physical space. A common material label
realizes the two Hausdorff distances for every pulse. -/
structure Shape (P : ℝ → Space ≃ₜ Space) (k T : ℝ) (x : Space) : Prop where
  diameter : ∀ t ∈ Icc 0 T,
    diam (P t '' range (Forms.torusMap w.v.R w.v.z)) =
      a k t * diam (range (Forms.torusMap w.v.R w.v.z))
  distance : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    hausdorffDist (P t '' range (Forms.torusMap w.v.R w.v.z))
      (P s '' range (Forms.torusMap w.v.R w.v.z)) = |k| * |t-s| * ‖x‖
  enclosed : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    hausdorffDist (P t '' core w.v.R w.v.z) (P s '' core w.v.R w.v.z) = |k| * |t-s| * ‖x‖
  nonrigid : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s → ∀ f : Space → Space, Isometry f →
    f '' (P t '' range (Forms.torusMap w.v.R w.v.z)) ≠ P s '' range (Forms.torusMap w.v.R w.v.z)
  outside : ∀ t ∈ Icc 0 T, EqOn (P t) id (range (Forms.torusMap w.v.S w.v.w))

/-- The label and the positive radius are fixed before choosing the masses,
the duration, the two tolerances, the rate or the actual solution. -/
theorem shape :
    ∃ x ∈ range (Forms.torusMap w.v.R w.v.z), 0 < ‖x‖ ∧
      IsMaxOn (fun y => ‖y‖) (closure (core w.v.R w.v.z)) x ∧
      ∀ {ρ σ T ε η k : ℝ} {P : ℝ → Space ≃ₜ Space},
        Pulse w ρ σ T ε η k P → Shape w P k T x := by
  obtain ⟨x,hx,p,j⟩ := radius w.wall
  have f := Faces.first w.wall
  have m := f.subset.trans frontier_subset_closure
  have c := w.v.dom.ci.of_isClosed_subset (f.symm ▸ isClosed_frontier) m
  refine ⟨x,hx,p,j,?_⟩
  intro ρ σ T ε η k P h
  refine ⟨fun t ht => (h.radial_map ht).diameter c m,?_,?_,?_,?_⟩
  · intro t ht s hs
    exact (h.radial_map ht).distance (h.radial_map hs) c m hx (fun _ h => j (m h))
  · intro t ht s hs
    rw [← hausdorffDist_closure,← (P t).image_closure,← (P s).image_closure]
    exact (h.radial_map ht).distance (h.radial_map hs) w.v.dom.ci Subset.rfl (m hx) j
  · intro t ht s hs n f i
    exact (h.radial_map ht).no_isometry (h.radial_map hs) c m
      (torus_nontrivial w.v.dom.inner) h.active n i
  intro t ht y hy
  exact h.outside t ht (fun b => pathComponentIn_subset b hy)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

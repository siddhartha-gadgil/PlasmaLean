/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterShapeRigidity

/-! # A torus image determines its bounded side -/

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

namespace Outer

namespace Slip

open Outer.Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem inside (o : IsOpen E) (k : IsCompact (closure E)) (c : IsPreconnected (closure E)ᶜ)
    (a : IsOpen D) (j : IsCompact (closure D)) (e : frontier D = frontier E) :
    D ⊆ E := by
  have h : (closure E)ᶜ ⊆ D ∪ (closure D)ᶜ := by
    intro x hx
    by_cases b : x ∈ D
    · exact Or.inl b
    refine Or.inr fun i => hx (frontier_subset_closure (e.subset ?_))
    rw [a.frontier_eq]
    exact ⟨i,b⟩
  have v : Disjoint D (closure D)ᶜ :=
    disjoint_left.mpr (fun _ x y => y (subset_closure x))
  rcases c.subset_or_subset a isClosed_closure.isOpen_compl v h with b|b
  · apply False.elim
    apply (k.union j).ne_univ
    apply eq_univ_of_forall
    intro x
    by_cases q : x ∈ closure E
    · exact Or.inl q
    exact Or.inr (subset_closure (b q))
  intro x hx
  by_contra n
  have l : x ∈ closure E := by_contra fun y => b y (subset_closure hx)
  have g : x ∈ frontier D := e.symm.subset (by rw [o.frontier_eq]; exact ⟨l,n⟩)
  rw [a.frontier_eq] at g
  exact g.2 hx

theorem same_region {P Q : Space ≃ₜ Space} (o : IsOpen E) (k : IsCompact (closure E))
    (c : IsPreconnected (closure E)ᶜ) (e : P '' frontier E = Q '' frontier E) :
    P '' E = Q '' E := by
  have i (R : Space ≃ₜ Space) : IsCompact (closure (R '' E)) := by
    rw [← R.image_closure]
    exact k.image R.continuous
  have j (R : Space ≃ₜ Space) : IsPreconnected (closure (R '' E))ᶜ := by
    rw [← R.image_closure,← image_compl_eq R.bijective]
    exact c.image _ R.continuous.continuousOn
  rw [P.image_frontier,Q.image_frontier] at e
  exact Subset.antisymm
    (inside (Q.isOpenMap _ o) (i Q) (j Q) (P.isOpenMap _ o) (i P) e)
    (inside (P.isOpenMap _ o) (i P) (j P) (Q.isOpenMap _ o) (i Q) e.symm)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}

include u

theorem exterior : IsPreconnected (closure (core v.S v.w))ᶜ := by
  rw [← u.outer,← Ψ.image_closure,← image_compl_eq Ψ.bijective]
  exact (o.exterior_connected u.ref.oo).image _ Ψ.continuous.continuousOn

theorem image_shape (e : Shape v m t d) (p : 0 < 1+d.1) :
    m.gap t '' core v.S v.w = move d '' core v.S v.w := by
  let Q : Space ≃ₜ Space := (Homeomorph.smulOfNeZero _ p.ne').trans (Homeomorph.addRight d.2)
  exact same_region (P:=m.gap t) (Q:=Q) v.dom.oo v.dom.co (exterior u) e

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRetract

/-! # A closed embedded interface cannot cover only part of this torus -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem complete_region {E : Set Space} (o : IsOpen E) (k : IsCompact (closure E))
    (c : IsPreconnected (closure E)ᶜ) (r : interior (closure E) ⊆ E) (g : IsPreconnected E)
    (a : IsOpen D) (j : IsCompact (closure D)) (n : D.Nonempty) (e : frontier D ⊆ frontier E) :
    D = E := by
  have v : Disjoint D (closure D)ᶜ :=
    disjoint_left.mpr (fun _ x y => y (subset_closure x))
  have h (x) (hx : x ∉ frontier E) : x ∈ D ∪ (closure D)ᶜ := by
    by_cases b : x ∈ D
    · exact Or.inl b
    exact Or.inr fun i => hx (e (by rw [a.frontier_eq]; exact ⟨i,b⟩))
  have y : (closure E)ᶜ ⊆ D ∪ (closure D)ᶜ :=
    fun _ hx => h _ fun t => hx (frontier_subset_closure t)
  have t : D ⊆ closure E := by
    rcases c.subset_or_subset a isClosed_closure.isOpen_compl v y with b|b
    · apply False.elim
      apply (k.union j).ne_univ
      apply eq_univ_of_forall
      intro x
      by_cases q : x ∈ closure E
      · exact Or.inl q
      exact Or.inr (subset_closure (b q))
    exact fun _ hx => by_contra fun l => b l (subset_closure hx)
  have f : D ⊆ E := (show D ⊆ interior (closure E) by
    simpa only [a.interior_eq] using interior_mono t).trans r
  have m : E ⊆ D ∪ (closure D)ᶜ :=
    fun _ hx => h _ fun l => (show _ ∈ closure E \ E by rwa [← o.frontier_eq]).2 hx
  apply Subset.antisymm f
  rcases g.subset_or_subset a isClosed_closure.isOpen_compl v m with b|b
  · exact b
  obtain ⟨x,hx⟩ := n
  exact (b (f hx) (subset_closure hx)).elim

theorem regular_region (a : o.Outward (core o.R o.z)) :
    interior (closure (core o.R o.z)) ⊆ core o.R o.z := by
  intro x hx
  by_contra l
  have b : x ∈ frontier (core o.R o.z) :=
    ⟨interior_subset hx,fun i => l (interior_subset i)⟩
  rw [← Faces.face a] at b
  obtain ⟨q,rfl⟩ := b
  obtain ⟨δ,p,i⟩ := a
  obtain ⟨ε,h,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let r := min δ ε / 2
  have t : 0 < r := half_pos (lt_min p h)
  have m := half_lt_self (lt_min p h)
  apply (i _ ⟨t,m.trans_le (min_le_left _ _)⟩ q).2
  apply k
  rw [mem_ball,← show o.tube (0,q) = o.toTestFace.map q from by
    simp [CurvedFace.tube,CurvedFace.ray],o.tube_dist,sub_zero,abs_of_pos t]
  exact m.trans_le (min_le_right _ _)

include u

theorem face_eq {P Q : Space ≃ₜ Space} (e : P '' range (Forms.torusMap v.S v.w) ⊆
    Q '' range (Forms.torusMap v.S v.w)) :
    P '' frontier (core v.S v.w) = Q '' frontier (core v.S v.w) := by
  have k (R : Space ≃ₜ Space) : IsCompact (closure (R '' core v.S v.w)) := by
    rw [← R.image_closure]
    exact v.dom.co.image R.continuous
  have l : IsPreconnected (closure (Q '' core v.S v.w))ᶜ := by
    rw [← Q.image_closure,← image_compl_eq Q.bijective]
    exact (exterior u).image _ Q.continuous.continuousOn
  have r : interior (closure (Q '' core v.S v.w)) ⊆ Q '' core v.S v.w := by
    rw [← Q.image_closure,← Q.image_interior,← u.outer,← Ψ.image_closure,← Ψ.image_interior]
    exact image_mono (image_mono (regular_region u.ref.oo))
  have n : (core v.S v.w).Nonempty := by
    rw [← u.outer]
    exact Set.Nonempty.image Ψ ⟨_,u.ref.nest (subset_closure u.axis)⟩
  have g : IsPreconnected (core v.S v.w) :=
    (isPathConnected_pathComponentIn (pathComponentIn_nonempty_iff.mp n)).isConnected.isPreconnected
  rw [Faces.last u,P.image_frontier,Q.image_frontier] at e
  rw [P.image_frontier,Q.image_frontier,complete_region (Q.isOpenMap _ v.dom.oo) (k Q) l r
    (g.image _ Q.continuous.continuousOn) (P.isOpenMap _ v.dom.oo) (k P) (n.image P) e]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

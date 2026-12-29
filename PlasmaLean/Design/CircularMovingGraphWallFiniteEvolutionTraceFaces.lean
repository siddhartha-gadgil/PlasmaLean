/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionVelocity

/-! # Individual interfaces determined by the open core and half-open shell -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


namespace Faces

/-- The inner face is precisely the part of the shell outside its interior. -/
theorem inner {A O : Set Space} (a : IsOpen A) (o : IsOpen O) (k : closure A ⊆ O) :
    frontier A = (O \ A) \ interior (O \ A) := by
  rw [frontier,a.interior_eq,sdiff_eq (s := O),interior_inter,o.interior_eq,interior_compl]
  ext x
  exact ⟨fun h => ⟨⟨k h.1,h.2⟩,fun m => m.2 h.1⟩,
    fun h => ⟨by_contra fun n => h.2 ⟨h.1.1,n⟩,h.1.2⟩⟩

/-- The outer face is precisely the part of the closed shell omitted
by the shell itself. This distinguishes the two components globally. -/
theorem outer {A O : Set Space} (a : IsOpen A) (o : IsOpen O) (k : closure A ⊆ O) :
    frontier O = closure (O \ A) \ (O \ A) := by
  rw [frontier,o.interior_eq]
  have e : closure (O \ A) ⊆ Aᶜ :=
    closure_minimal (fun _ h => h.2) a.isClosed_compl
  ext x
  exact ⟨fun h => ⟨closure_sdiff ⟨h.1,fun b => h.2 (k b)⟩,fun m => h.2 m.1⟩,
    fun h => ⟨closure_mono sdiff_subset h.1,fun m => h.2 ⟨m,e h.1⟩⟩⟩

theorem shell {A O : Set Space} (a : IsOpen A) (o : IsOpen O) (k : closure A ⊆ O)
    {P Q : Space ≃ₜ Space} (h : P '' (O \ A) = Q '' (O \ A)) :
    P '' frontier A = Q '' frontier A ∧ P '' frontier O = Q '' frontier O := by
  rw [inner a o k,outer a o k]
  constructor
  · rw [image_sdiff P.injective,image_sdiff Q.injective,P.image_interior,Q.image_interior,h]
  · rw [image_sdiff P.injective,image_sdiff Q.injective,P.image_closure,Q.image_closure,h]

theorem face (a : i.Outward (core i.R i.z)) :
    range i.toTestFace.map = frontier (core i.R i.z) := by
  refine Set.Subset.antisymm ?_ (frontier_core a)
  intro x hx
  refine ⟨?_,fun m => pathComponentIn_subset (interior_subset m) hx⟩
  rw [i.closure_core_eq a]
  exact Or.inr hx

include u

theorem nested : closure (core v.R v.z) ⊆ core v.S v.w := by
  rw [← u.inner,← u.outer,← Ψ.image_closure]
  exact image_mono u.ref.nest

theorem first : range (torusMap v.R v.z) = frontier (core v.R v.z) := by
  rw [← u.first,← u.inner,← Ψ.image_frontier,← face u.ref.oi]
  exact range_comp Ψ _

theorem last : range (torusMap v.S v.w) = frontier (core v.S v.w) := by
  rw [← u.last,← u.outer,← Ψ.image_frontier,← face u.ref.oo]
  exact range_comp Ψ _

end Faces

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

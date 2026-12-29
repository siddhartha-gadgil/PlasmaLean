/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteSlipCells

/-! # Using open-cell slips as trials in the nonlinear minimum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallPath.Nonlinear

namespace Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)


open Endpoint

/-- Adjoining a null part of the boundary leaves all required closed-form
pairings, mass moments and admissibility unchanged in this direction. -/
theorem convert {Ω : Set Space} {γ : ℝ} {X : Space → Space} {m : Space → ℝ}
    (sub : Ω ⊆ D) (eq : volume.restrict Ω = volume.restrict D)
    (w : Preserved Ω X ∧ Mass Ω γ m) : Preserved D X ∧ Mass D γ m := by
  obtain ⟨⟨m₁,t⟩,p,n,h,k⟩ := w
  unfold IntegrableOn at n h
  rw [eq] at m₁ p n h k
  refine ⟨⟨m₁,fun A a c => ?_⟩,p,n,h,k⟩
  obtain ⟨R,op,s,r⟩ := a
  rw [← eq]
  exact t A ⟨R,op,(closure_mono sub).trans s,r⟩ fun x hx => c x (sub hx)

/-- The same pushed fields and densities are legitimate inputs to the
finite-amplitude estimate, whose shell integral includes the inner surface.
The shell map need not agree with the core map on their common face. -/
def Trials (v : TraceVacuum l j A B G F) (W : Set Space) : Prop :=
  ∃ η > (0:ℝ), ∀ {T S : Space ≃ₜ Space},
    Candidate (core v.R v.z) η T →
    Candidate (core v.S v.w \ closure (core v.R v.z)) η S →
    ∀ {Z : Space → Space}, NullFlux (W \ core v.S v.w) Z → ∀ γ : ℝ,
    ∃ r : Trial v W γ,
      r.X = pushField T v.F - v.F ∧ r.Y = pushField S v.G - v.G ∧ r.Z = Z ∧
      r.n = density T ∧ r.m = density S

include u in
theorem trials : Trials v W := by
  obtain ⟨η,e,t⟩ := cells u
  refine ⟨η,e,?_⟩
  intro T S a d Z z γ
  obtain ⟨i,o⟩ := t a d γ
  have sub : core v.S v.w \ closure (core v.R v.z) ⊆ core v.S v.w \ core v.R v.z :=
    fun _ h => ⟨h.1,fun m => h.2 (subset_closure m)⟩
  have j := convert sub (measure u) o
  exact ⟨⟨_,_,_,_,_,i.1,j.1,z,i.2,j.2⟩,rfl,rfl,rfl,rfl,rfl⟩

end Slip
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

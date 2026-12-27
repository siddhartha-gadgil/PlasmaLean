/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTests
public import PlasmaLean.Design.CircularMovingGraphWallCurvature
public import PlasmaLean.Design.CircularMovingGraphBurnRetainJoint

/-! # The all-mode fixed-wall estimate for the actual pressure profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Forms Vacuum Frequency
open scoped ContDiff

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D K W : Set Space}
    {l μ p q : ℝ} {j : Jet K 0} {A B G F : VectorModes} {H : Space → Space}

/-- The magnetic part of twice the ideal energy in magnetic units.
The chart normals are inward. The squares of the two normal heights
make their sign convention immaterial. -/
def WallLower {A B G F : Map3} (v : TraceVacuum l j A B G F) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ) : Prop :=
  ∀ (f g : Label) (E : ℝ), ContDiff ℝ 1 f → Periodic f → ContDiff ℝ 1 g → Periodic g →
    WallTests (torusMap v.R v.z) (torusMap v.S v.w) v.F v.G (H+v.correction.Y)
      (core v.R v.z) (core v.S v.w) W f g E →
    E/2 + weightedRow i f f + weightedRow o g g ≤ E +
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g ∧
    i.loadHalf f + o.loadHalf g ≤ C*E

variable (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated G) (evaluated F))

private theorem small_four {δ : ℝ}
    (mi : movedPoint Ψ i = torusMap v.R v.z)
    (mo : movedPoint Ψ o = torusMap v.S v.w)
    {Ω : Set Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (s : SmallPiola Ψ i l i.X A δ ∧ SmallPiola Ψ i l i.Y B δ ∧
      SmallPiola Ψ o l o.X G δ ∧ SmallPiola Ψ o l o.Y F δ) :
    SmallTraces i o l (piolaTrace Ψ i (v.F ∘ torusMap v.R v.z))
      (piolaTrace Ψ i (v.G ∘ torusMap v.R v.z)) (piolaTrace Ψ o (v.G ∘ torusMap v.S v.w))
      (piolaTrace Ψ o ((H+v.correction.Y) ∘ torusMap v.S v.w)) δ := by
  have a : v.F ∘ torusMap v.R v.z = l • evaluated A := funext v.trace₁
  have b : v.G ∘ torusMap v.R v.z = l • evaluated B := funext v.trace₂
  have c : v.G ∘ torusMap v.S v.w = l • evaluated G := funext v.trace₃
  have d : (H+v.correction.Y) ∘ torusMap v.S v.w = l • evaluated F := by
    have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
    funext z
    have t := v.trace₄ z
    rw [ev] at t
    exact t
  rw [a,b,c,d]
  exact ⟨s.1 (by rw [mi]; exact v.tangent₁),
    s.2.1 (by rw [mi]; exact v.tangent₂),
    s.2.2.1 (by rw [mo]; exact v.tangent₃),
    s.2.2.2 (by rw [mo]; exact v.tangent₄)⟩

theorem StableLoads.lower {M : CurvedFace → ℝ → ℝ} {C δ : ℝ}
    (s : StableLoads M i o l W δ C) (r : ReferenceStack i o l μ p q U V D)
    (u : WallBuffer o K W) (reg : RegularMove Ψ)
    (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (mi : movedPoint Ψ i = torusMap v.R v.z)
    (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (ew : Ψ '' W = W)
    {Ω : Set Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (small : SmallPiola Ψ i l i.X A δ ∧ SmallPiola Ψ i l i.Y B δ ∧
      SmallPiola Ψ o l o.X G δ ∧ SmallPiola Ψ o l o.Y F δ)
    {T : SurfacePair →ₗ[ℝ] (Space → Space)} {z : SurfacePair}
    (mov : ∀ y, Ψ y = y + T z y)
    (bd : CurvatureBound i o l (M i l) (M o l) T (z,A,B,G,F)) :
    WallLower v H i o Ψ W C := by
  intro f g E cf pf cg pg test
  have tr := small_four v mi mo vac sub ej small
  obtain ⟨x,y⟩ := s tr cf pf cg pg (test.pull r u reg dist mi mo ei eo ew)
  obtain ⟨a,b⟩ := bd v vac sub ej reg mov (congrFun mi) (congrFun mo) ei eo
  refine ⟨?_,y⟩
  linarith only [x,a f cf.continuous,b g cg.continuous]

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

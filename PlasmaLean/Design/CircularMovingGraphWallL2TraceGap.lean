/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Traces

/-! # Wall estimates in terms of the second fundamental form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

/-- A separate trace is allowed on each side of each pressure sheet. -/
def CurvatureGap (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y S Z : Space → Space)
    (f g : Label) (C E : ℝ) : Prop :=
  E/2 + weightedRow i f f + weightedRow o g g ≤ E +
      Load.potential (traceCost i Ψ X Y) f + Load.potential (traceCost o Ψ S Z) g ∧
    i.loadHalf f + o.loadHalf g ≤ C*E ∧ Half i f ∧ Half o g

theorem trace_gap {S : Space → Space}
    (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ)
    (a : TraceControl i l (M i l) (δ/2) Ψ X Y)
    (b : TraceControl o l (M o l) (δ/2) Ψ S Z)
    (h : Square f) (k : Square g)
    (load : PulledLoads i o (W \ core o.R o.z) (pullDensity i Ψ X)
      (pullDensity i Ψ Y) (pullDensity o Ψ S) (pullDensity o Ψ Z) f g E) :
    CurvatureGap i o Ψ X Y S Z f g C E := by
  have st : WallL2.SmallTraces i o l (pullDensity i Ψ X) (pullDensity i Ψ Y)
      (pullDensity o Ψ S) (pullDensity o Ψ Z) (δ/2) := ⟨a.a,a.b,b.a,b.b⟩
  exact with_potentials r u a.basis b.basis
    (fun cf pf cg pg => stable s r u pd st cf pf cg pg)
    a.cont b.cont a.bound b.bound h k load

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

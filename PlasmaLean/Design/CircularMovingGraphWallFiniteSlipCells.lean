/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteSlipOpen

/-! # Independent cell slips with a common displacement tolerance -/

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


namespace Cells

open Endpoint

/-- One threshold works for every magnetic field with the specified side
regularity, divergence and tangency. The maps need not agree on a face. -/
def Permits (D : Set Space) (η : ℝ) : Prop :=
  ∀ {X : Space → Space} {K : Set Space}, Side D X → NoThrough D K X →
    ∀ {T : Space ≃ₜ Space}, Candidate D η T → ∀ γ : ℝ,
      Preserved D (pushField T X - X) ∧ Mass D γ (density T)

theorem permits {η : ℝ}
    (h : ∀ T, Slip D η T → Relation.EqvGen (Step D) id ⇑T) : Permits D η := by
  intro X K s k T a γ
  exact ⟨a.preserved h s k,a.mass s γ⟩

/-- The choice of the tolerance uses only the two regions. -/
theorem pair (ra : Retreat D) (ca : IsCompact (closure D))
    (rb : Retreat W) (cb : IsCompact (closure W)) :
    ∃ η > (0:ℝ), Permits D η ∧ Permits W η := by
  obtain ⟨δ,pδ,h⟩ := ra.connect ca
  obtain ⟨ε,pε,k⟩ := rb.connect cb
  exact ⟨min δ ε,lt_min pδ pε,
    permits fun T a => h T (a.mono (min_le_left _ _)),
    permits fun T a => k T (a.mono (min_le_right _ _))⟩

end Cells

include u in
theorem threshold :
    ∃ η > (0:ℝ), Cells.Permits (core v.R v.z) η ∧
      Cells.Permits (core v.S v.w \ closure (core v.R v.z)) η := by
  have h := (Endpoint.inner_retreat i u.ref.oi u.ref.dom.ci).move u.reg
  rw [u.inner] at h
  exact Cells.pair h (inner_side v).cp (retreat u) (side u).cp

/-- Independent ambient isotopies or C² endpoints close in position alone.
Both the geometric hypothesis and the closed tests use the open shell,
with the entire inner sheet removed. -/
def Admissible (v : TraceVacuum l j A B G F) : Prop :=
  ∃ η > (0:ℝ), ∀ {T S : Space ≃ₜ Space},
    (MaterialPath (core v.R v.z) T ∨ Slip (core v.R v.z) η T) →
    (MaterialPath (core v.S v.w \ closure (core v.R v.z)) S ∨
      Slip (core v.S v.w \ closure (core v.R v.z)) η S) →
    ∀ γ : ℝ,
    (Preserved (core v.R v.z) (pushField T v.F - v.F) ∧
      Mass (core v.R v.z) γ (density T)) ∧
    (Preserved (core v.S v.w \ closure (core v.R v.z)) (pushField S v.G - v.G) ∧
      Mass (core v.S v.w \ closure (core v.R v.z)) γ (density S))

include u in
theorem cells : Admissible v := by
  obtain ⟨η,e,a,b⟩ := threshold u
  exact ⟨η,e,fun m n γ =>
    ⟨a (inner_side v) (MaterialPath.inner_noThrough v) m γ,
     b (side u) (tangent u) n γ⟩⟩

end Slip
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

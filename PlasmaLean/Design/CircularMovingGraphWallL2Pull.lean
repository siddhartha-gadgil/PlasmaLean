/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Transport

/-! # The physical wall tests imply all four reference loads under C² moves -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}

theorem wall_push {D : Set Space} {E R : ℝ} (c : ContDiff ℝ 2 Ψ)
    (en : 0 ≤ E) (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (md : MeasurableSet D) (cd : IsCompact (closure D))
    {A : Space → Space} (test : ClosedTest (closure D) A)
    (h : R^2 ≤ E * ∫ x in Ψ '' D, ‖transported Ψ A x‖^2) :
    R^2 ≤ 2*E * ∫ x in D, ‖A x‖^2 := by
  apply (h.trans (mul_le_mul_of_nonneg_left (closed_cost c md cd test dist) en)).trans_eq
  ring

theorem pull {l μ p q : ℝ} {U V D K W P Q : Set Space}
    {B C : Plane → Space} {X Y Z : Space → Space} {f g : Plane → ℝ} {E : ℝ}
    (h : WallTests B C X Y Z P Q W f g E)
    (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (mi : movedPoint Ψ i = B) (mo : movedPoint Ψ o = C)
    (ei : Ψ '' core i.R i.z = P) (eo : Ψ '' core o.R o.z = Q)
    (ew : Ψ '' W = W) :
    PulledLoads i o (W \ core o.R o.z)
      (piolaTrace Ψ i (X ∘ B)) (piolaTrace Ψ i (Y ∘ B))
      (piolaTrace Ψ o (Y ∘ C)) (piolaTrace Ψ o (Z ∘ C)) f g E := by
  have a := r.dom.oi.measurableSet
  have b := r.dom.oo.measurableSet
  refine ⟨h.nonneg,?_,?_,?_⟩
  · intro A test
    apply wall_push c h.nonneg dist a r.dom.ci test
    have t := closed_transport c iv test
    rw [ei] at t ⊢
    rw [← pull_pair mi]
    exact h.first _ t
  · intro A test
    have cp : IsCompact (closure (middleDomain i o)) :=
      r.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    apply wall_push c h.nonneg dist (b.diff a) cp test
    have t := closed_transport c iv test
    unfold middleDomain at t
    rw [Set.image_sdiff Ψ.injective,ei,eo] at t ⊢
    rw [← pull_pair mi,← pull_pair mo]
    exact h.middle _ t
  · intro A test
    have cp : IsCompact (closure (W \ core o.R o.z)) :=
      u.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    apply wall_push c h.nonneg dist (u.op.measurableSet.diff b) cp test
    have t := closed_transport c iv test
    rw [Set.image_sdiff Ψ.injective,ew,eo] at t ⊢
    rw [← pull_pair mo]
    exact h.last _ t

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

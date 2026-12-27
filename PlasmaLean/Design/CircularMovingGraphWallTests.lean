/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallBuffer
public import PlasmaLean.Design.CircularMovingGraphWallParamPair

/-! # All three magnetic tests in the physical vessel -/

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

open CurvedFace
open scoped ContDiff

/-- Work of an Eulerian boundary variation against a fixed closed form. -/
def facePair (S : Plane → Space) (X : Space → Space) (f : Plane → ℝ)
    (A : Space → Space) : ℝ :=
  ∫ q, f q * ⟪faceJac S q • X (S q),A (S q)⟫ ∂cellMeasure

/-- The magnetic part of the ideal variation controls these tests by
Cauchy. All areas, fields and volume integrals here are physical.
Only the difference of the two middle loads enters. -/
structure WallTests (B C : Plane → Space) (X Y Z : Space → Space)
    (P Q W : Set Space) (f g : Plane → ℝ) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  first : ∀ A, ClosedTest (closure P) A →
    (facePair B X f A)^2 ≤ E * ∫ x in P, ‖A x‖^2
  middle : ∀ A, ClosedTest (closure (Q \ P)) A →
    (facePair B Y f A - facePair C Y g A)^2 ≤ E * ∫ x in Q \ P, ‖A x‖^2
  last : ∀ A, ClosedTest (closure (W \ Q)) A →
    (facePair C Z g A)^2 ≤ E * ∫ x in W \ Q, ‖A x‖^2

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}

theorem pull_pair {B : Plane → Space} (m : movedPoint Ψ i = B)
    (X : Space → Space) (f : Plane → ℝ) (A : Space → Space) :
    facePair B X f (transported Ψ A) =
    i.loadWork f (piolaTrace Ψ i (X ∘ B)) A := by
  subst B
  unfold facePair loadWork
  apply integral_congr_ae
  filter_upwards with q
  simp only [piolaTrace,movedPoint,Function.comp_apply,real_inner_smul_left,transported_pair]

theorem RegularMove.wall_push {D : Set Space} {E R : ℝ} (reg : RegularMove Ψ)
    (en : 0 ≤ E) (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (md : MeasurableSet D) (cd : IsCompact (closure D))
    {A : Space → Space} (test : ClosedTest (closure D) A)
    (h : R^2 ≤ E * ∫ x in Ψ '' D, ‖transported Ψ A x‖^2) :
    R^2 ≤ 2*E * ∫ x in D, ‖A x‖^2 := by
  apply (h.trans (mul_le_mul_of_nonneg_left (reg.closed_cost md cd test dist) en)).trans_eq
  ring

theorem WallTests.pull {l μ p q : ℝ} {U V D K W P Q : Set Space}
    {B C : Plane → Space} {X Y Z : Space → Space} {f g : Plane → ℝ} {E : ℝ}
    (h : WallTests B C X Y Z P Q W f g E)
    (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (reg : RegularMove Ψ)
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
    apply reg.wall_push h.nonneg dist a r.dom.ci test
    have t := reg.closed_transport test
    rw [ei] at t ⊢
    rw [← pull_pair mi]
    exact h.first _ t
  · intro A test
    have cp : IsCompact (closure (middleDomain i o)) :=
      r.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    apply reg.wall_push h.nonneg dist (b.diff a) cp test
    have t := reg.closed_transport test
    unfold middleDomain at t
    rw [Set.image_sdiff Ψ.injective,ei,eo] at t ⊢
    rw [← pull_pair mi,← pull_pair mo]
    exact h.middle _ t
  · intro A test
    have cp : IsCompact (closure (W \ core o.R o.z)) :=
      u.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    apply reg.wall_push h.nonneg dist (u.op.measurableSet.diff b) cp test
    have t := reg.closed_transport test
    rw [Set.image_sdiff Ψ.injective,ew,eo] at t ⊢
    rw [← pull_pair mo]
    exact h.last _ t

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

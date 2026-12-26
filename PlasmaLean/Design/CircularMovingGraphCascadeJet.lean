/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeSource

/-! # Strong angular jets preserve the triangular hierarchy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


variable {f : gradientSpace U} (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
  (ca : MatrixData (n+1) A) (ia : (matrix U A).IsInvertible)

private theorem operator_rate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} {v f : ℝ → E} {J : E →L[ℝ] E} {w x : E} {M : E →L[ℝ] E}
    (db : HasDerivAt B J 0) (dv : HasDerivAt v w 0) (b : B 0 = M) (z : v 0 = x)
    (e : ∀ t, B t (v t) = f t) : deriv f 0 = M w + J x := by
  have h := db.clm_apply dv
  rw [b,z] at h
  rw [← show (fun t => B t (v t)) = f from funext e,h.deriv,add_comm]

include mu inv ca ia

theorem Cascade.rate (h : Cascade A (n+1) (matrix U A v)) :
    HasDerivAt (fun t => P.pullGradient U t v) (P.orbitJet v) 0 :=
  ((h.orbit mu inv ca ia).differentiable (by simp) 0).hasDerivAt

theorem Cascade.product {B : ShapeCoefficient} (c : MatrixData (n+1) B)
    (h : Cascade A (n+1) (matrix U A v)) :
    ∃ g : gradientSpace U, Cascade A n g ∧
      deriv (P.translatedLoad (matrix U B v)) 0 = matrix U B (P.orbitJet v) + g := by
  obtain ⟨J,cj,dj⟩ := c.operator_rate mu inv
  refine ⟨matrix U J v,.step J v cj (h.lower (Nat.le_succ n)),?_⟩
  exact operator_rate_apply dj (h.rate mu inv ca ia) (P.translatedOperator_zero mu inv _)
    (by rw [P.pullGradient_zero mu inv]; rfl) (P.translated_equation mu inv rfl)

theorem Cascade.jet_of_load (h : Cascade A (n+1) (matrix U A v))
    (k : Cascade A n (deriv (P.translatedLoad (matrix U A v)) 0)) :
    Cascade A n (matrix U A (P.orbitJet v)) := by
  obtain ⟨g,cg,e⟩ := h.product mu inv ca ia ca
  rw [e] at k
  simpa only [add_sub_cancel_right] using Cascade.sub _ _ k cg

theorem Cascade.load_rate (h : Cascade A (n+1) f) :
    Cascade A n (deriv (P.translatedLoad f) 0) := by
  induction h with
  | source f F c k e => exact source_rate mu inv e c k
  | add f g x y a b =>
    have eq : P.translatedLoad (f+g) = P.translatedLoad f + P.translatedLoad g := by
      funext t
      simp [translatedLoad]
    rw [eq,deriv_add ((x.load_regular mu inv ca ia).differentiable (by simp) 0)
      ((y.load_regular mu inv ca ia).differentiable (by simp) 0)]
    exact .add _ _ a b
  | sub f g x y a b =>
    have eq : P.translatedLoad (f-g) = P.translatedLoad f - P.translatedLoad g := by
      funext t
      simp [translatedLoad]
    rw [eq,deriv_sub ((x.load_regular mu inv ca ia).differentiable (by simp) 0)
      ((y.load_regular mu inv ca ia).differentiable (by simp) 0)]
    exact .sub _ _ a b
  | step B w c x ih =>
    have jet := x.jet_of_load mu inv ca ia ih
    obtain ⟨g,cg,e⟩ := x.product mu inv ca ia c
    rw [e]
    exact .add _ _ (.step B _ (c.lower (Nat.le_succ n)) jet) cg

/-- A domain-preserving angular derivative consumes exactly one order of data. -/
theorem Cascade.jet (h : Cascade A (n+1) (matrix U A v)) :
    Cascade A n (matrix U A (P.orbitJet v)) :=
  h.jet_of_load mu inv ca ia (h.load_rate mu inv ca ia)

theorem Cascade.iterated_succ (h : Cascade A (n+1) (matrix U A v)) (j : ℕ) :
    iteratedDeriv (j+1) (fun t => P.pullGradient U t v) 0 =
      iteratedDeriv j (fun t => P.pullGradient U t (P.orbitJet v)) 0 := by
  have e : deriv (fun t => P.pullGradient U t v) =
      fun t => P.pullGradient U t (P.orbitJet v) := by
    funext t
    have z := deriv_comp_add_const (fun t => P.pullGradient U t v) t 0
    simp only [zero_add,P.pullGradient_add mu inv] at z
    exact z.symm.trans (((P.pullGradient U t).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (h.rate mu inv ca ia)).deriv)
  rw [iteratedDeriv_succ',e]

omit ca in
theorem Cascade.iterated (j : ℕ) (ca' : MatrixData (n+j) A)
    (h : Cascade A (n+j) (matrix U A v)) :
    Cascade A n (matrix U A (iteratedDeriv j (fun t => P.pullGradient U t v) 0)) := by
  induction j generalizing v with
  | zero => simpa only [Nat.add_zero,iteratedDeriv_zero,P.pullGradient_zero mu inv,
      ContinuousLinearMap.id_apply] using h
  | succ j ih =>
    rw [← Nat.add_assoc] at h ca'
    rw [h.iterated_succ mu inv ca' ia]
    exact ih (ca'.lower (Nat.le_succ _)) (h.jet mu inv ca' ia)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist

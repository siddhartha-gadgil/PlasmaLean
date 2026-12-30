/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterMetric
public import PlasmaLean.Design.CircularMovingPhysicalControl

/-! # A bounded periodic lift of the straight embedding and the traced vector field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

def straightLift (K : ℝ → Map3) (y : ℝ) (z : Angles) : Vector3 :=
  fun j => complexify (fun p => K y p j) z

structure MovingStraight (K : ℝ → Map3) (W : Set ℝ) (s C : ℝ) : Prop where
  bound : SweepBound W (Newton.strip s) C (straightLift K)
  hol : ∀ y ∈ W, ∀ z ∈ Newton.strip s, DifferentiableAt ℂ (straightLift K y) z
  trace : ∀ y ∈ W, ∀ p, straightLift K y (embedPoint p) = liftVector (K y p)
  periodic : ∀ y ∈ W, ∀ a t,
    straightLift K y (a+2*π,t) = straightLift K y (a,t) ∧
    straightLift K y (a,t+2*π) = straightLift K y (a,t)

theorem MovingStraight.narrow {K : ℝ → Map3} {W W' : Set ℝ} {s s' C C' : ℝ}
    (h : MovingStraight K W s C) (f : W' ⊆ W) (i : s' ≤ s) (e : C ≤ C') :
    MovingStraight K W' s' C' := by
  have u : Newton.strip s' ⊆ Newton.strip s := fun _ q => ⟨q.1.trans_le i,q.2.trans_le i⟩
  exact ⟨((h.bound.mono u).restrict f).raise e,
    fun _ hy _ hz => h.hol _ (f hy) _ (u hz),fun _ hy => h.trace _ (f hy),
    fun _ hy => h.periodic _ (f hy)⟩

theorem straight {A : ℝ → Angles → Vector3} {K : ℝ → Map3}
    {W : Set ℝ} {S : Set Angles} {s C : ℝ}
    (b : SweepBound W S C A) (ps : 0 < s) (inc : ∀ p ∈ box, ball (embedPoint p) s ⊆ S)
    (aa : ∀ y ∈ W, AnalyticOnNhd ℂ (A y) S)
    (ak : ∀ y ∈ W, AnalyticOnNhd ℝ (K y) univ)
    (pa : ∀ y ∈ W, ∀ a t, K y (a+2*π,t) = K y (a,t))
    (pu : ∀ y ∈ W, ∀ a t, K y (a,t+2*π) = K y (a,t))
    (eq : ∀ y ∈ W, ∀ p ∈ box, A y (embedPoint p) = liftVector (K y p)) :
    MovingStraight K W s C := by
  have all (j : Fin 3) := (b.component j).extend (h := fun y p => K y p j) ps inc
    (fun y hy z hz => ((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp
      (aa y hy z hz))
    (fun y hy z hz => ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).analyticAt _).comp
      (ak y hy z hz))
    (fun y hy a t => by rw [pa y hy]) (fun y hy a t => by rw [pu y hy])
    (fun y hy p hp => congrFun (eq y hy p hp) j)
  refine ⟨⟨b.1,?_,?_⟩,?_,?_,?_⟩
  · intro y hy z hz
    exact (pi_norm_le_iff_of_nonneg b.1).mpr (fun j => (all j).1.1 y hy z hz)
  · intro x hx y hy z hz
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg b.1 (abs_nonneg _))).mpr
      (fun j => (all j).1.2 x hx y hy z hz)
  · intro y hy z hz
    exact differentiableAt_pi.mpr (fun j => ((all j).2 y hy).2.2 z hz |>.differentiableAt)
  · intro y hy p
    exact funext fun j => ((all j).2 y hy).1 p
  intro y hy a t
  exact ⟨funext (fun j => (((all j).2 y hy).2.1 a t).1),
    funext (fun j => (((all j).2 y hy).2.1 a t).2)⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

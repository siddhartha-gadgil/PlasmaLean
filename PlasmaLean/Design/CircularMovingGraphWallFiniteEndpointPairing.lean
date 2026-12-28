/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointChain

/-! # Flux pairing under homotopy of possibly singular maps -/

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


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Endpoint

/-- A pullback integral that makes sense even when the map is singular. -/
def period (D : Set Space) (L X F : Space → Space) :=
  ∫ x in D, ⟪L (F x), fderiv ℝ F x (X x)⟫

theorem slice {P : ℝ × Space → Space} (c : ContDiff ℝ 2 P) (t : ℝ) :
    period D L X (fun x => P (t,x)) = ∫ x in D, MaterialPath.work P L X (t,x) := by
  apply integral_congr_ae
  filter_upwards with x
  have dt : HasFDerivAt (fun y => P (t,y))
      ((fderiv ℝ P (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    ((c.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  rw [dt.fderiv]
  rfl

theorem invariant (s : Side D B) (no : NoThrough D K B)
    (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X)
    (same : EqOn X B D) (closed : ∀ x ∈ D, fieldCurl L x = 0) {F G : Space → Space}
    (e : Relation.EqvGen (Step D) F G) :
    period D L X F = period D L X G := by
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel _ _ h =>
    obtain ⟨P,c,rfl,rfl,m⟩ := h
    rw [slice c,slice c]
    exact (MaterialPath.invariant s no c a b same
      (fun t ht x hx => closed _ (m t ht x hx))).symm

end Endpoint

namespace Slip

/-- Any smooth endpoint connected to the identity through ordinary
cell-valued maps preserves all closed-test pairings. Only the endpoint
itself needs to be a diffeomorphism of the cell. -/
theorem pairing (m : Slip D δ T) (e : Relation.EqvGen (Endpoint.Step D) id ⇑T)
    (s : Side D B) (no : NoThrough D K B)
    (ext : ∃ Ω, IsOpen Ω ∧ closure D ⊆ Ω ∧ ContDiffOn ℝ 1 A Ω)
    (closed : ∀ x ∈ D, fieldCurl A x = 0) :
    (∫ x in D, ⟪pushField T B x,A x⟫) = ∫ x in D, ⟪B x,A x⟫ := by
  obtain ⟨Ω,op,sub,c⟩ := ext
  obtain ⟨L,a,_,ea⟩ := cut_regular s.cp op sub (by norm_num) c
  obtain ⟨Ω',op',sub',c'⟩ := s.ext
  obtain ⟨X,b,_,eb⟩ := cut_regular s.cp op' sub' (by norm_num) c'
  have d : EqOn X B D := fun _ hx => (eb _ (subset_closure hx)).eq_of_nhds
  have h : EqOn L A D := fun _ hx => (ea _ (subset_closure hx)).eq_of_nhds
  have z (x) (hx : x ∈ D) : fieldCurl L x = 0 := by
    rw [fieldCurl,(ea _ (subset_closure hx)).fderiv_eq]
    exact closed _ hx
  have ct : ContDiff ℝ 2 (fun p : ℝ × Space => T p.2) := m.smooth.comp contDiff_snd
  refine (MaterialPath.pull (Φ := fun _ => T) s ct h d 0 m.keep m.positive).trans ?_
  refine (Endpoint.slice ct 0).symm.trans ?_
  refine (Endpoint.invariant s no a b d z e).symm.trans ?_
  apply setIntegral_congr_fun s.md
  intro x hx
  simp [fderiv_id,h hx,d hx,real_inner_comm]

end Slip

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewInwards
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewPairing

/-! # Neighbourhood-closed and cell-closed plasma tests agree -/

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

namespace Audit
open FiniteLift WallVacuum

variable {D : Set Space} {U : Space → Space}

/-- The hypothesis uses only neighbourhood-closed tests. A time-dependent
pullback converges in the pairing with U as the inward displacement tends to zero. -/
theorem Inwards.preserved (a : Inwards D) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (z : NullFlux D U) : Preserved D U := by
  obtain ⟨R,c,i,m⟩ := a
  refine ⟨z.mem,?_⟩
  intro Y h j
  have y : PlasmaTest D Y := ⟨h,j⟩
  obtain ⟨Ω,_,sub,s⟩ := h
  let J := fun p : ℝ × Space =>
    (fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  let F := fun p : ℝ × Space => (J p).adjoint (Y (R p))
  have df (t x) : fderiv ℝ (fun u => R (t,u)) x = J (t,x) :=
    ((c.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  have cv : Continuous J := (c.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have cf : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ closure D) := by
    have ct : Continuous (fun p => (J p).adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).continuous.comp cv
    refine ct.continuousOn.clm_apply (s.continuousOn.comp c.continuous.continuousOn ?_)
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t ∈ Icc (0:ℝ) 1 at ht
    rcases ht.1.eq_or_lt with e|lt
    · subst t
      rw [i]
      exact sub hx
    exact sub (subset_closure (interior_subset (m t ⟨lt,ht.2⟩ x hx)))
  have l := pairing_limit cp md z.mem cf
  have e (t : ℝ) : (fun x => F (t,x)) =
      fun x => (fderiv ℝ (fun u => R (t,u)) x).adjoint (Y (R (t,x))) := by
    funext x
    rw [df]
  have b : (fun x => F (0,x)) = Y := by
    rw [e]
    have id' : (fun u => R (0,u)) = id := funext i
    funext x
    rw [id',i,fderiv_id]
    simp
  have t : (fun t => ∫ x in D, ⟪U x,F (t,x)⟫) =ᶠ[𝓝[>] (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have ct : ContDiff ℝ 2 (fun x => R (t,x)) :=
      c.comp (contDiff_const.prodMk contDiff_id)
    have cl : ClosedTest (closure D) (fun x => F (t,x)) := by
      rw [e]
      exact interior_pull y ct (fun x hx => m t ht x hx)
    exact z.test _ cl
  have u := tendsto_nhds_unique (l.congr' t) tendsto_const_nhds
  exact (integral_congr_ae (ae_of_all _ fun x => congrArg (inner ℝ (U x)) (congrFun b.symm x))).trans u

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

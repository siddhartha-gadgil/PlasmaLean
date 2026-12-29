/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetRigid

/-! # A common spatial modulus for the equilibrium fields on the transition region -/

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

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {B : Space → Space} {I : Set ℝ} {D E Ω : Set Space}
    {c x : Space} {t τ L ε : ℝ} {P : ℝ → Space ≃ₜ Space}

theorem jet_smooth {f : Profile MHD.Index} (a : ContDiffAt ℝ ∞ f x)
    (i : MHD.Index) (w : Limit.Word) : ContDiffAt ℝ ∞ (Limit.jet f i w) x := by
  induction w with
  | nil => exact contDiffAt_pi.mp a i
  | cons j w ih =>
    change ContDiffAt ℝ ∞ (fun y => fderiv ℝ (Limit.jet f i w) y (coordVec j)) x
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem background_continuous (o : IsOpen Ω) (s : Side Ω B) (m : buffer φ ⊆ Ω)
    (i : MHD.Index) (w : Limit.Word) :
    ContinuousOn (Limit.jet (MHD.quiet B 0) i w) (buffer φ) := by
  intro x hx
  have d : ContDiffAt ℝ ∞ (MHD.quiet B 0) x :=
    MHD.launch_regular contDiffAt_const (MHD.side_analytic o s (m hx)).contDiffAt
  exact (jet_smooth d i w).continuousAt.continuousWithinAt

theorem background_modulus (d : Cut φ D E) (o : IsOpen Ω) (s : Side Ω B)
    (m : buffer φ ⊆ Ω) (e : 0 < ε) :
    ∃ η > (0:ℝ), ∀ i, ∀ w ∈ words 4, ∀ t : ℝ, ∀ x ∈ buffer φ, ∀ y ∈ buffer φ,
      ‖x - y‖ < η → |Limit.jet (MHD.quiet B t) i w x - Limit.jet (MHD.quiet B t) i w y| < ε := by
  have k : IsCompact (buffer φ) := band_compact d.smooth d.compact (by norm_num) _
  suffices h : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i, ∀ w ∈ words 4, ∀ t : ℝ, ∀ x ∈ buffer φ,
      ∀ y ∈ buffer φ, ‖x - y‖ < η →
        |Limit.jet (MHD.quiet B t) i w x - Limit.jet (MHD.quiet B t) i w y| < ε by
    obtain ⟨η,hη,a⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨η,hη,a⟩
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset _).mpr
  intro w hw
  obtain ⟨η,p,h⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous (background_continuous o s m i w)) ε e
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)] with δ hδ
  intro t x hx y hy b
  have a := h x hx y hy (by rw [dist_eq_norm]; exact b.trans hδ)
  rw [Real.dist_eq] at a
  exact a

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTranslate

/-! # Exact spatial comparison outside the deforming part of the shell -/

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

theorem affine_rate {w : Space} (q : Regular P) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) (a : ∀ s ∈ I, P s x = x + s • w) :
    Material.velocity P t x = w := by
  have g : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
  have b : HasDerivWithinAt (fun s => P s x) w I t :=
    g.hasDerivWithinAt.congr a (a _ ht)
  exact ((rate_R q t x).hasDerivWithinAt.derivWithin d).symm.trans (b.derivWithin d)

theorem rigid_patch (r : ∀ t ∈ I, Slice φ c P t) (d : Cut φ D E)
    (hx : x ∉ transition φ) :
    ∃ w : Space, ‖w‖ ≤ ‖c‖ ∧ ∀ᶠ y in 𝓝 x, y ∉ transition φ ∧
      ∀ s ∈ I, P s y = y + s • w := by
  by_cases a : φ x < 7/32
  · refine ⟨0,by simp,?_⟩
    filter_upwards [d.smooth.continuous.continuousAt.eventually (gt_mem_nhds a)] with y hy
    exact ⟨fun k => (not_le.mpr hy) k.1,fun s hs => by
      rw [smul_zero,add_zero]; exact ((r _ hs).low _ hy).1⟩
  have b : 25/32 < φ x := lt_of_not_ge (fun m => hx ⟨le_of_not_gt a,m⟩)
  refine ⟨c,le_rfl,?_⟩
  filter_upwards [d.smooth.continuous.continuousAt.eventually (lt_mem_nhds b)] with y hy
  exact ⟨fun k => (not_le.mpr hy) k.2,fun _ hs => ((r _ hs).high _ hy).1⟩

theorem rigid_germ {w : Space} (r : Slice φ c P t) (d : Cut φ D E) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t)
    (m : ∀ᶠ y in 𝓝 x, y ∉ transition φ ∧ ∀ s ∈ I, P s y = y + s • w)
    (B : Space → Space) :
    (fun y => MHD.physical B P t (y + t • w)) =ᶠ[𝓝 x] MHD.launch (fun _ => w) B := by
  filter_upwards [m] with y hy
  have g := affine_rate r.regular ht u hy.2
  obtain ⟨n,h⟩ := r.unchanged d hy.1 B
  rw [← hy.2 _ ht,MHD.physical,n,h,spatialVelocity,Function.comp_apply,
    Homeomorph.symm_apply_apply,g]
  rfl

/-- The only possible change outside the transition region is the
constant velocity added to the zeroth order jet. The estimate works for
every order and every ambient field representative. -/
theorem rigid_bound (r : ∀ t ∈ I, Slice φ c P t) (d : Cut φ D E) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : x ∉ transition φ)
    (B : Space → Space) (i : MHD.Index) (w : Limit.Word) :
    |Limit.jet (MHD.physical B P t) i w (P t x) - Limit.jet (MHD.quiet B t) i w x| ≤ ‖c‖ := by
  obtain ⟨a,p,m⟩ := rigid_patch r d hx
  rw [m.self_of_nhds.2 _ ht,shift_jet,MHD.jet_equal (rigid_germ (r _ ht) d ht u m B)]
  exact (moving_jet _ _ _ _ _ _).trans p

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

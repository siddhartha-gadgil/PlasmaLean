/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationGreen

/-! # Local elliptic regularity for the patched scalar potential -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

theorem poisson_step {n : ℕ} (p : 2 ≤ n) (c : ContDiffAt ℝ n u x)
    (h : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (GraphJet.lap u) x) :
    ContDiffAt ℝ (↑(n+1) : ℕ∞ω) u x := by
  obtain ⟨a,ca,ka,ea⟩ := compact_germ c
  obtain ⟨f,cf,kf,ef⟩ := compact_germ h
  have e := (lap_congr ea).trans ef.symm
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp e
  have w := weak (ca.of_le (by exact_mod_cast p)) ka
    (show EqOn (GraphJet.lap a) f (ball x r) from fun _ q => sub q)
  have d := ca.continuous.locallyIntegrable (μ := volume)
  have pc := show 0 < r/3 by positivity
  have t := recover_regular_order (n := n+1) d
    (fun m y => by obtain rfl := Nat.succ.inj y; exact ca) cf kf pc
  let B := ball x (r/3)
  have m : a =ᵐ[volume.restrict B] recover a f (r/3) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_ball),
      ae_restrict_of_ae (w.ae d cf.continuous kf pc)] with y hy u
    apply u
    intro z hz
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by
      linarith only [mem_ball.mp hy,mem_closedBall.mp hz,pr]))
  have l := Measure.eqOn_of_ae_eq m ca.continuous.continuousOn t.continuous.continuousOn
    (by rw [show interior B = B from isOpen_ball.interior_eq]; exact subset_closure)
  have j : a =ᶠ[𝓝 x] recover a f (r/3) := by
    filter_upwards [ball_mem_nhds x pc] with y hy using l hy
  exact t.contDiffAt.congr_of_eventuallyEq (ea.symm.trans j)

theorem lap_four (c : ContDiffAt ℝ 2 u x)
    (h : ContDiffAt ℝ 4 (GraphJet.lap u) x) : ContDiffAt ℝ 4 u x := by
  have m := poisson_step (n := 2) le_rfl c (h.of_le (by norm_num))
  exact poisson_step (n := 3) (by norm_num) m h

theorem closed_three (a : ContDiffAt ℝ 1 B x)
    (c : ∀ᶠ z in 𝓝 x, fieldCurl B z = 0)
    (h : ContDiffAt ℝ 4 (fieldDiv B) x) : ContDiffAt ℝ 3 B x := by
  have test : ClosedTest {x} B := by
    obtain ⟨U,v,o,m⟩ := _root_.mem_nhds_iff.mp ((a.eventually (by simp)).and c)
    exact ⟨U,o,singleton_subset_iff.mpr m,
      fun y hy => (v hy).1.contDiffWithinAt,fun y hy => (v hy).2⟩
  obtain ⟨f,e⟩ := test.local_form x (mem_singleton _)
  have d : ContDiffAt ℝ 2 f x := by
    rw [show (2 : ℕ∞ω) = ↑(1:ℕ) + 1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => innerSL ℝ (B z),⟨_,e,?_⟩,?_⟩
    · intro z hz
      have y : fderiv ℝ f z = innerSL ℝ (B z) := ContinuousLinearMap.ext fun v => (hz v).1
      dsimp only
      rw [← y]
      exact (hz 0).2.hasFDerivAt
    simpa [Function.comp_def] using (innerSL ℝ (E := Space)).contDiff.contDiffAt.comp x a
  have q : gradient f =ᶠ[𝓝 x] B := by
    filter_upwards [e] with z hz
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans (hz v).1
  have g : GraphJet.lap f =ᶠ[𝓝 x] fieldDiv B := by
    filter_upwards [q.eventually_nhds] with y hy
    rw [GraphJet.lap,fieldDiv,fieldDiv,(show gradient f =ᶠ[𝓝 y] B from hy).fderiv_eq]
  have l := lap_four d (h.congr_of_eventuallyEq g)
  have j : ContDiffAt ℝ 3 (gradient f) x :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (l.fderiv_right (by norm_num))
  exact j.congr_of_eventuallyEq q.symm

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

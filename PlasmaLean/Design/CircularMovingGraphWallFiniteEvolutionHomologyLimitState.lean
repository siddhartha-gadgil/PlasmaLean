/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitScale

/-! # Simultaneous material stability up to both sides of the moving sheet -/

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

namespace Homology

open Hyperbolic Interior

variable {D E : Set Space} {φ : Space → ℝ} {B : Space → Space}
    {L τ : ℝ} {P : ℝ → ℝ → Space ≃ₜ Space} {Z : ℝ → ℝ → Profile MHD.Index}


/-- Comparison at fixed material labels. Each field is compared on its own
closed side of the moving sheet, so the two traces remain distinct. -/
structure RestBound (D E : Set Space) (F B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (ε : ℝ) : Prop where
  speed : ∀ t ∈ I, ∀ x, ‖Material.velocity P t x‖ < ε
  displacement : ∀ t ∈ I, ∀ x, ‖P t x - x‖ < ε
  density : ∀ t ∈ I, ∀ x, |Nonlinear.density (P t) (P t x) - 1| < ε
  core : ∀ t ∈ I, ∀ x ∈ closure D, ‖pushField (P t) F (P t x) - F x‖ < ε
  magnetic : ∀ t ∈ I, ∀ x ∈ closure (E \ D), ‖pushField (P t) B (P t x) - B x‖ < ε

theorem rest_limit {F : Space → Space} (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ) (f : Side D F) (s : Side (E \ D) B)
    (ε : ℝ) (p : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ k ∈ Icc (-δ) δ, k ∈ Icc (-L) L ∧
      RestBound D E F B (P k) (Icc 0 τ) ε := by
  obtain ⟨η,y,hB⟩ := Metric.uniformContinuousOn_iff.mp
    (s.cp.uniformContinuousOn_of_continuous s.cont) _ (half_pos p)
  apply small_interval
  have p₀ : 0 < ε/8 := by positivity
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr pL) pL,slow d pL pt r e p,
    close_positions d pL pt r e (lt_min p y),e.near pt p₀,small_scale pt 3 1 p,
    small_field_factor pt f p,small_field_factor pt s p] with k hk speed pos nz fac co sh
  have u := r k hk
  refine ⟨hk,speed,fun t ht x => (lt_min_iff.mp (pos t ht x)).1,?_,?_,?_⟩
  · intro t ht x
    by_cases i : x ∈ Drift.transition φ
    · have j := (u.slice t ht).image_transition (mem_image_of_mem _ i)
      rw [u.density t ht j]
      exact (nz.read p₀.le ht (Drift.testing_sub _ j)).2.1.trans_lt (by linarith only [p])
    by_cases l : φ x < 7/32
    · rw [((u.slice t ht).low_fields d.smooth.continuous l B).1,sub_self,abs_zero]
      exact p
    have hi : 25/32 < φ x := lt_of_not_ge (fun m => i ⟨le_of_not_gt l,m⟩)
    rw [(u.slice t ht).high_density d.smooth.continuous hi]
    simpa only [mul_one] using fac t ht
  · intro t ht x hx
    rw [((u.slice t ht).core_state d hx F).2.2]
    exact co t ht x hx
  intro t ht x hx
  by_cases i : x ∈ Drift.transition φ
  · have j := (u.slice t ht).image_transition (mem_image_of_mem _ i)
    rw [u.magnetic t ht j]
    have l := Drift.testing_sub _ j
    have w := hB _ (subset_closure (d.in_shell l)) _ hx
      (by rw [dist_eq_norm]; exact (lt_min_iff.mp (pos t ht x)).2)
    rw [dist_eq_norm] at w
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (B (P k t x)) _)
      (by linarith only [w,(nz.read p₀.le ht l).2.2,p])
  by_cases l : φ x < 7/32
  · rw [((u.slice t ht).low_fields d.smooth.continuous l B).2,sub_self,norm_zero]
    exact p
  have hi : 25/32 < φ x := lt_of_not_ge (fun m => i ⟨le_of_not_gt l,m⟩)
  rw [(u.slice t ht).high_flux d.smooth.continuous hi]
  exact sh t ht x hx

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

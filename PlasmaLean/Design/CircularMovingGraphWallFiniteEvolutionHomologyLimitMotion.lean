/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyUniform
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyVolume

/-! # Uniform convergence of particle velocities and positions -/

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

theorem small_interval {f : ℝ → Prop} (u : ∀ᶠ k in 𝓝 (0:ℝ), f k) :
    ∃ δ > (0:ℝ), ∀ k ∈ Icc (-δ) δ, f k := by
  obtain ⟨δ,q,w⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨δ/2,half_pos q,?_⟩
  intro k hk
  exact w (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hk).trans_lt (half_lt_self q))

theorem EquilibriumLimit.near (e : EquilibriumLimit φ B Z τ) (pt : 0 < τ)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), Drift.Near φ B (Z k) (Icc 0 τ) ε := by
  obtain ⟨δ,q,f⟩ := e ε p
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr q) q] with k hk t ht x hx i
  have m : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr pt.le).trans ht.1,ht.2⟩
  exact (f k (abs_lt.mpr hk) i [] (by simp) t m x hx).le

variable (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ)
include d pL pt r e

theorem slow {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 τ, ∀ x, ‖Material.velocity (P k) t x‖ < ε := by
  obtain ⟨R,q,m⟩ := bounded_support d.compact
  have g := div_pos p (by positivity : (0:ℝ) < 4*R)
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr pL) pL,
    Icc_mem_nhds (neg_lt_zero.mpr g) g,e.near pt (by positivity : 0 < ε/4)]
    with k hk b z t ht x
  have h := r k hk
  rw [h.velocity t ht]
  apply lt_of_le_of_lt (joined_bound m (h.scale t ht) (abs_le.mpr b)
    (show 0 ≤ 2*(ε/4) by positivity) (fun _ hx => (z.read (by positivity) ht hx).1) _)
  rw [show 2*(ε/(4*R))*R = ε/2 by field_simp; ring]
  exact max_lt (by linarith only [p]) (half_lt_self p)

theorem close_positions {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 τ, ∀ x, ‖P k t x - x‖ < ε := by
  have y := div_pos (half_pos p) pt
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr pL) pL,
    slow d pL pt r e y] with k hk b t ht x
  have h := r k hk
  have j := Drift.label_displacement_le (h.slice t ht).regular h.start (convex_Icc _ _)
    (left_mem_Icc.mpr pt.le) ht (fun s hs => (b s hs x).le)
  rw [abs_of_nonneg ht.1] at j
  exact (j.trans (mul_le_mul_of_nonneg_left ht.2 y.le)).trans_lt
    (by rw [div_mul_cancel₀ _ pt.ne']; exact half_lt_self p)

theorem displacement_limit (ε : ℝ) (p : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ k ∈ Icc (-δ) δ, ∀ t ∈ Icc 0 τ, ∀ x, ‖P k t x - x‖ < ε :=
  small_interval (close_positions d pL pt r e p)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

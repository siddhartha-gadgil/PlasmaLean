/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitMotion

/-! # Convergence of homologous density and flux factors -/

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

theorem small_scale (pt : 0 < τ) (n : ℕ) (M : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 τ, |(a k t)⁻¹ ^ n - 1| * M < ε := by
  have c : ContinuousAt (fun u : ℝ => |(1+u)⁻¹ ^ n - 1| * M) 0 :=
    ((((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).pow n).sub
      continuousAt_const).abs.mul continuousAt_const
  have p₀ : |(1+(0:ℝ))⁻¹ ^ n - 1| * M < ε := by simpa using p
  obtain ⟨δ,q,h⟩ := Metric.mem_nhds_iff.mp (c (gt_mem_nhds p₀))
  have r := div_pos q pt
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr r) r] with k hk t ht
  apply h
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg k)).trans_lt
    ((lt_div_iff₀ pt).mp (abs_lt.mpr hk))

theorem small_field_factor (pt : 0 < τ) (s : Side D B) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 τ, ∀ x ∈ closure D,
      ‖(a k t)⁻¹ ^ 2 • B x - B x‖ < ε := by
  obtain ⟨M,m⟩ := s.cp.exists_bound_of_continuousOn s.cont
  filter_upwards [small_scale pt 2 M p] with k hk t ht x hx
  rw [show (a k t)⁻¹ ^ 2 • B x - B x = ((a k t)⁻¹ ^ 2 - 1) • B x by
    rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (m x hx) (abs_nonneg _)).trans_lt (hk t ht)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

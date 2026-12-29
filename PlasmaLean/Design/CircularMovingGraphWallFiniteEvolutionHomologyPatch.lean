/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyNormal

/-! # A quantitative normal component on a fixed open patch of the inner sheet -/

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

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}


theorem normal_patch (z : Plane) (p : 0 < ‖sheet w z‖)
    (m : IsMaxOn (fun y => ‖y‖) (closure (core w.v.R w.v.z)) (sheet w z)) :
    ∃ r > (0:ℝ), ∀ y ∈ ball z r, ∀ v : Plane,
      ‖sheet w z‖ / 2 ≤ ‖sheet w y - fderiv ℝ (sheet w) y v‖ := by
  let L := fderiv ℝ (sheet w)
  have s : Continuous L := (sheet_smooth w).continuous_fderiv (by norm_num)
  obtain ⟨g,e⟩ := (L z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (w.v.dom.inner.immersion z))
  let G := g.toContinuousLinearMap
  have b (v : Plane) : ‖v‖ ≤ ‖G‖*‖L z v‖ := by
    have u : G (L z v) = v := congrArg (fun l : Plane →ₗ[ℝ] Plane => l v) e
    simpa only [u] using G.le_opNorm (L z v)
  have a : Continuous (fun y => ‖L y - L z‖ * ‖G‖) :=
    (s.sub continuous_const).norm.mul continuous_const
  have c : Continuous (fun y => ‖sheet w z - sheet w y‖) :=
    (continuous_const.sub (sheet_smooth w).continuous).norm
  have l : ∀ᶠ y in 𝓝 z, ‖L y - L z‖ * ‖G‖ < 1/4 :=
    a.continuousAt.eventually (gt_mem_nhds (by simp))
  have j : ∀ᶠ y in 𝓝 z, ‖sheet w z - sheet w y‖ < ‖sheet w z‖ / 4 :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa using (show (0:ℝ) < ‖sheet w z‖ / 4 by positivity)))
  obtain ⟨r,q,h⟩ := Metric.mem_nhds_iff.mp (l.and j)
  refine ⟨r,q,?_⟩
  intro y hy v
  have k : ‖L y v - L z v‖ ≤ (1/4)*‖L z v‖ := by
    apply le_trans ((L y - L z).le_opNorm v)
    apply le_trans (mul_le_mul_of_nonneg_left (b v) (norm_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h hy).1.le (norm_nonneg _)
  have i : ‖sheet w z - L z v‖^2 = ‖sheet w z‖^2 + ‖L z v‖^2 := by
    rw [norm_sub_sq_real,show ⟪sheet w z,L z v⟫ = 0 from normal w z m v]
    ring
  have i₁ : ‖sheet w z‖ ≤ ‖sheet w z - L z v‖ :=
    le_of_sq_le_sq (by linarith only [i,sq_nonneg ‖L z v‖]) (norm_nonneg _)
  have i₂ : ‖L z v‖ ≤ ‖sheet w z - L z v‖ :=
    le_of_sq_le_sq (by linarith only [i,sq_nonneg ‖sheet w z‖]) (norm_nonneg _)
  change _ ≤ ‖sheet w y - L y v‖
  linarith only [i₁,i₂,k,(h hy).2,norm_sub_le_norm_sub_add_norm_sub (sheet w z)
    (sheet w y) (L z v),norm_sub_le_norm_sub_add_norm_sub (sheet w y) (L y v) (L z v)]

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

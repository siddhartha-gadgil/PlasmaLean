/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPatch

/-! # A fixed patch moves normally at least half as fast as the Hausdorff speed -/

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


/-- An open patch prescribed by the device before all pulse parameters.
At its center the velocity is normal and attains the Hausdorff speed.
On the entire patch this speed can be reduced by at most a factor of two
by subtracting arbitrary tangent vectors of the physical sheet. -/
theorem transverse :
    ∃ z : Plane, 0 < ‖sheet w z‖ ∧ ∃ r > (0:ℝ),
      ∀ {ρ σ T ε η k : ℝ} {P : ℝ → Space ≃ₜ Space},
        0 < T → Pulse w ρ σ T ε η k P →
        Shape w P k T (sheet w z) ∧
        ∀ t ∈ Icc 0 T, ‖Material.velocity P t (sheet w z)‖ = |k| * ‖sheet w z‖ ∧
          (∀ v : Plane, ⟪Material.velocity P t (sheet w z), fderiv ℝ (P t ∘ sheet w) z v⟫ = 0) ∧
          ∀ y ∈ ball z r, ∀ v : Plane, |k| * ‖sheet w z‖ / 2 ≤
            ‖Material.velocity P t (sheet w y) - fderiv ℝ (P t ∘ sheet w) y v‖ := by
  obtain ⟨_,⟨z,rfl⟩,p,m,f⟩ := shape w
  obtain ⟨r,q,b⟩ := normal_patch w z p m
  refine ⟨z,p,r,q,?_⟩
  intro ρ σ T ε η k P pt h
  refine ⟨f h,?_⟩
  intro t ht
  rw [h.velocity pt ht z,norm_smul,Real.norm_eq_abs]
  refine ⟨rfl,?_,?_⟩
  · intro v
    rw [h.tangent ht z v,real_inner_smul_left,real_inner_smul_right,normal w z m v,
      mul_zero,mul_zero]
  intro y hy v
  have e : a k t • fderiv ℝ (sheet w) y v =
      k • fderiv ℝ (sheet w) y ((a k t / k) • v) := by
    rw [map_smul,smul_smul,mul_div_cancel₀ _ h.active]
  rw [h.velocity pt ht y,h.tangent ht y v,e,← smul_sub,norm_smul,Real.norm_eq_abs,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b y hy _) (abs_nonneg k)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

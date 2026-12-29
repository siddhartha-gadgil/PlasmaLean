/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleTravelling

/-! # Oppositely changing density zones expand with the plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

theorem ball_back {x z : Space} {r : ℝ}
    (h : z ∈ ball (L • x) (L*r)) (pl : 0 < L) :
    Dilation.back L z ∈ ball x r := by
  rw [Metric.mem_ball,dist_eq_norm] at h ⊢
  rw [← mul_lt_mul_iff_right₀ pl,show L * ‖Dilation.back L z - x‖ =
      ‖L • (Dilation.back L z - x)‖ by rw [norm_smul,Real.norm_of_nonneg pl.le],
    smul_sub,Dilation.back,smul_inv_smul₀ pl.ne']
  exact h

theorem opposite {Ω : Set Space} {k : ℝ} (h : Drift.OppositeRates P Ω T k) :
    Drift.OppositeRates (path pl P) (Dilation.back L ⁻¹' Ω) (L*T) (k/L) := by
  obtain ⟨x,y,r,p,b,c,d,f,g⟩ := h
  refine ⟨L • x,L • y,L*r,mul_pos pl p,fun _ hz => b (ball_back hz pl),
    fun _ hz => c (ball_back hz pl),
    Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp d (ball_back hx pl) (ball_back hy pl)),?_,?_⟩
  · intro t ht s hs st z hz
    rw [density_path,density_path,back_point,back_point,div_eq_mul_inv,mul_assoc,mul_sub]
    exact f _ (pulse_time pl _ ht) _ (pulse_time pl _ hs)
      (mul_lt_mul_of_pos_left st (inv_pos.mpr pl)) _ (ball_back hz pl)
  · intro t ht s hs st z hz
    rw [density_path,density_path,back_point,back_point,div_eq_mul_inv,mul_assoc,mul_sub]
    exact g _ (pulse_time pl _ ht) _ (pulse_time pl _ hs)
      (mul_lt_mul_of_pos_left st (inv_pos.mpr pl)) _ (ball_back hz pl)

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

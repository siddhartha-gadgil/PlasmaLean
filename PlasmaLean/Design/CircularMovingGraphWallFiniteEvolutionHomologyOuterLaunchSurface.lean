/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJumps

/-! # The surface term depends on the auxiliary lift only through its normal trace -/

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

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def surfaceRate (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B X : Space → Space) (g : Plane → ℝ)
    (p γ : ℝ) :=
  ∫ z, movedArea Ψ o z * (-pressureRate B X 0 p γ (movedPoint Ψ o z)) * g z ∂cellMeasure

theorem load_normal (B X V : Space → Space) (p γ : ℝ) (x n : Space)
    (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (curl : fieldCurl B x = 0) (tan : ⟪B x,n⟫ = 0) :
    ⟪loadRate B X V p γ x (V x),n⟫ =
      ⟪endFlux V B 0 x,n⟫ + (-pressureRate B X 0 p γ x) * ⟪V x,n⟫ := by
  rw [endFlux_normal dv db curl tan,loadRate]
  change ⟪(-(‖B x‖^2/2)) • (-(fderiv ℝ V x (V x))) +
    (fieldDiv V x * (-(‖B x‖^2/2)) - pressureRate B X V p γ x) • V x,n⟫ = _
  rw [pressureRate,pressureRate,Pi.zero_apply,zero_sub,map_sub,map_neg,inner_add_left,
    real_inner_smul_left,inner_neg_left,real_inner_smul_left,WallPath.total,volumeFlux,
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_add_right,
    inner_sub_right,inner_add_right,inner_neg_right,real_inner_comm (fderiv ℝ B x (V x))]
  ring

include u

theorem load_outer (X : Space → Space) (c : ContDiff ℝ 1 V) (p γ : ℝ) (z : Plane) :
    areaRate Ψ o (fun x => loadRate v.G X V p γ x (V x)) z =
      areaRate Ψ o (endFlux V v.G 0) z +
      movedArea Ψ o z * (-pressureRate v.G X 0 p γ (movedPoint Ψ o z)) * trace Ψ o V z := by
  have e : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [u.last]
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  rw [areaRate,areaRate,trace,load_normal v.G X V _ _ _ _
    (c.differentiable one_ne_zero _) ((field_smooth u z).differentiableAt one_ne_zero)
    (shell_curl u z) e]
  ring

theorem sheet_response (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 V) (r γ : ℝ) :
    sheet Ψ o (loadRate v.G X V r γ) V - movedFlux Ψ o (endFlux V v.G 0) =
      surfaceRate Ψ o v.G X (trace Ψ o V) r γ := by
  have t (Y : Space → Space) (k : ContDiff ℝ 1 Y) :
      Integrable (areaRate Ψ o (fun x => loadRate v.G Y V r γ x (V x))) cellMeasure := by
    refine sheet_int u ?_ c.continuous
    rw [← u.last]
    rintro _ ⟨y,rfl⟩
    exact continuous_load (field_smooth u y) k c _ _
  have j : Integrable (areaRate Ψ o (endFlux V v.G 0)) cellMeasure := by
    refine (t 0 contDiff_const).congr (Eventually.of_forall ?_)
    intro y
    rw [load_outer u 0 c r γ y]
    simp [pressureRate,fieldDiv,← trace_eq_div]
  rw [sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,surfaceRate,
    ← integral_sub (t X b) j]
  apply integral_congr_ae
  filter_upwards with z
  rw [load_outer u X c r γ z,add_sub_cancel_left]

theorem response_form (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 2 V) (k : HasCompactSupport V)
    (γ : ℝ) :
    response Ψ o v X V μ p q γ = innerEnergy Ψ i v V +
      (4/3)*(μ*(p-q))*(∫ x in core v.R v.z, fieldDiv V x ^ 2) +
      surfaceRate Ψ o v.G X (trace Ψ o V) (μ*q) γ := by
  rw [response,plasma_bulk u c k,← sheet_response u b (c.of_le (by norm_num)),mul_zero]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

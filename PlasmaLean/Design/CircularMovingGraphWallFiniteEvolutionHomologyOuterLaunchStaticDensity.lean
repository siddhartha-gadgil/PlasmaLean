/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedWork

/-! # The negative total pressure as an angular density -/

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


/-- Reference sheet pressure, including both magnetic and gas terms,
with inward sign and parametrized surface area. -/
def staticDensity (_u : WallData v H μ p q b i o U J D W Ψ C) (y : Plane) :=
  movedArea Ψ o y * -(‖v.G (movedPoint Ψ o y)‖^2/2 + μ*q)

include u

theorem static_integral :
    ∃ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Homeomorph.refl _) Y ∧
      ∀ Z, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
        (∫ y in W \ core v.S v.w, first Z Y 0 y) =
          ∫ z, staticDensity u z * trace Ψ o Z z ∂cellMeasure := by
  have j := Rest.solution u zero_lt_one zero_lt_one (by norm_num : (1:ℝ) < 2) univ
  obtain ⟨Y,a,h⟩ := j.equations 0 (mem_univ _)
  refine ⟨Y,a,fun Z c d => ?_⟩
  have t := pressure_transport u j.motion (mem_univ _) h (c.of_le (by norm_num)) d
    j.motion.gap (fun x _ => Gap.positive (j.motion.chart _ (mem_univ _)) x) rfl
  change (∫ y in id '' (W \ core v.S v.w), first Z Y 0 y) = _ at t
  rw [image_id] at t
  rw [t,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with z
  simp [areaRate,staticDensity,trace,fluxPull,pressure,rest,Homeomorph.refl,pushField,
    density,ContinuousLinearMap.det,real_inner_smul_left,mul_assoc]

theorem static_continuous : Continuous (staticDensity u) := by
  have b : Continuous (v.G ∘ movedPoint Ψ o) := continuous_iff_continuousAt.mpr
    fun y => (field_smooth u y).continuousAt.comp (u.reg.point_smooth o).continuous.continuousAt
  exact (u.reg.area_smooth o).continuous.mul
    (((b.norm.pow 2).div_const _).add continuous_const).neg

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

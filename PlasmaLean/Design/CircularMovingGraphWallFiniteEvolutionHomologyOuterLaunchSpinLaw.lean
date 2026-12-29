/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpin

/-! # Reduction to pressure work for initial combinations of spin and dilation -/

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
variable {A₀ B₀ : Matrix} {k : ℝ} {c : Space}
variable {d : ℝ × Space}


def mismatch (B X : Space → Space) (L : Matrix) (c : Space) (k p γ : ℝ) (x : Space) :=
  -2*k*‖B x‖^2 - 3*k*p*γ - pressureRate B X (spin L c) p γ x

namespace Similar

variable (a : Similar A₀ k)
include a

theorem pressure_pair (B X : Space → Space) (c : Space) (p γ : ℝ) (x w n : Space) :
    ⟪loadRate B X (spin A₀ c) p γ x w,n⟫ -
      ⟪loadMap B rest.shell rest.shell p 2 0 x (opposite A₀ k w),n⟫ =
    (mismatch B X A₀ c k p γ x + 3*k*p*γ) * ⟪w,n⟫ := by
  rw [first_load (Q:=rest.shell) (R:=rest.shell) rfl rfl,loadRate,a.spin_div,spin_gradient]
  change ⟪(-(‖B x‖^2 / 2)) • (-(A₀ w)) +
      (3*k * (-(‖B x‖^2 / 2)) - pressureRate B X (spin A₀ c) p γ x) • w,n⟫ -
    ⟪(-(‖B x‖^2 / 2)) • (opposite A₀ k w),n⟫ = _
  rw [mismatch,opposite_apply,inner_add_left,real_inner_smul_left,inner_neg_left,
    real_inner_smul_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left]
  ring

include u

theorem net (c : Space) :
    movedFlux Ψ o (spin A₀ c) = -(volume.real (core v.S v.w) * (3*k)) := by
  have e : ContDiff ℝ 1 (spin A₀ c) := (spin_smooth _ _).of_le (by norm_num)
  have j := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co e
  rw [u.outer] at j
  apply neg_injective
  rw [← j,neg_neg,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_congr_fun v.dom.oo.measurableSet (fun _ _ => a.spin_div _ _)

theorem spin_response (h : ContDiff ℝ 1 X) (c : Space) (γ : ℝ) :
    response Ψ o v X (spin A₀ c) μ p q γ + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) =
      ∫ y, mismatch v.G X A₀ c k (μ*q) γ (movedPoint Ψ o y) *
        areaRate Ψ o (spin A₀ c) y ∂cellMeasure := by
  have b : ContDiff ℝ 1 (spin A₀ c) := (spin_smooth _ _).of_le (by norm_num)
  have r : ContDiff ℝ 1 (opposite A₀ k ∘ spin A₀ c) := (opposite A₀ k).contDiff.comp b
  have s (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) : ContDiffAt ℝ 1 v.G x := by
    rw [← u.last] at hx
    obtain ⟨y,rfl⟩ := hx
    exact field_smooth u y
  have f (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) :
      ContinuousAt (loadMap v.G rest.shell rest.shell (μ*q) 2 0) x := by
    simp_rw [show loadMap v.G rest.shell rest.shell (μ*q) 2 0 =
      fun y => -(‖v.G y‖^2 / 2) • ContinuousLinearMap.id ℝ Space from
        funext fun y => first_load rfl rfl v.G (μ*q) 2 y]
    exact (((s x hx).continuousAt.norm.pow 2).div_const (2:ℝ)).neg.smul continuousAt_const
  have i := sheet_int u f r.continuous
  have j := sheet_int u (fun _ hx => continuous_load (s _ hx) h b (μ*q) γ) b.continuous
  have l := net u a c
  rw [Outer.Affine.flux_rate u.reg] at l
  rw [show 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) =
      -(3*k*(μ*q)*γ) * ∫ y, areaRate Ψ o (spin A₀ c) y ∂cellMeasure by rw [l]; ring,
    response,a.spin_volume,a.spin_volume,eq_neg_of_add_eq_zero_left (station u r),neg_add_eq_sub,
    sheet,sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,
    ← integral_const_mul,← integral_sub j i,
    ← integral_add (j.sub' i) ((area_int u b).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [areaRate,Function.comp_apply]
  rw [← mul_sub,a.pressure_pair]
  ring

end Similar

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

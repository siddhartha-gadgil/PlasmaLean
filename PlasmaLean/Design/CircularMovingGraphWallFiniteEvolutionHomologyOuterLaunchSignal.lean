/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStation

/-! # The observable pressure derivative for affine initial normal speed -/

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


theorem continuous_load {B : Space → Space} (k : ContDiffAt ℝ 1 B x)
    (h : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 V) (p γ : ℝ) :
    ContinuousAt (loadRate B X V p γ) x := by
  have f (Y : Space → Space) (c : ContDiff ℝ 1 Y) : ContinuousAt (fieldDiv Y) x := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact ((TauCeti.traceCLM ℝ Space).continuous.comp (c.continuous_fderiv one_ne_zero)).continuousAt
  have d := k.continuousAt_fderiv one_ne_zero
  have a := (h.continuous_fderiv one_ne_zero).continuousAt (x:=x)
  have g := (e.continuous_fderiv one_ne_zero).continuousAt (x:=x)
  have r := k.continuousAt
  have n := r.norm.pow 2
  have i : ContinuousAt (pressureRate B X V p γ) x :=
    (r.inner ((a.clm_apply r).add (d.clm_apply
      (e.continuous.continuousAt.sub h.continuous.continuousAt)))).sub
      ((n.add continuousAt_const).mul (f _ h))
  have v := (n.div_const (2:ℝ)).neg
  exact (v.smul g.neg).add ((((f _ e).mul v).sub i).smul continuousAt_const)

def signal (B X : Space → Space) (d : ℝ × Space) (p γ : ℝ) (x : Space) :=
  -2*d.1*‖B x‖^2 - pressureRate B X (Outer.Affine.change d) p γ x

theorem signal_pair (B X : Space → Space) (d : ℝ × Space) (p γ : ℝ) (x : Space)
    (w n : Space) :
    2*d.1 * ⟪loadMap B rest.shell rest.shell p 2 0 x w,n⟫ +
    ⟪loadRate B X (Outer.Affine.change d) p γ x w,n⟫ =
    signal B X d p γ x * ⟪w,n⟫ := by
  rw [first_load (Q:=rest.shell) (R:=rest.shell) rfl rfl,loadRate,affine_div,affine_deriv]
  change 2*d.1 * ⟪(-(‖B x‖^2 / 2)) • w,n⟫ +
    ⟪(-(‖B x‖^2 / 2)) • (-(d.1 • w)) +
      (3*d.1 * (-(‖B x‖^2 / 2)) - pressureRate B X (Outer.Affine.change d) p γ x) • w,n⟫ = _
  rw [signal,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_neg_left,
    real_inner_smul_left,real_inner_smul_left]
  ring

include u

theorem response_signal (h : ContDiff ℝ 1 X) (d : ℝ × Space) (γ : ℝ) :
    response Ψ o v X (Outer.Affine.change d) μ p q γ =
      ∫ y, signal v.G X d (μ*q) γ (movedPoint Ψ o y) *
        areaRate Ψ o (Outer.Affine.change d) y ∂cellMeasure := by
  have c : ContDiff ℝ 1 (Outer.Affine.change d) := (Outer.Affine.smooth d).of_le (by norm_num)
  have s (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) : ContDiffAt ℝ 1 v.G x := by
    obtain ⟨Ω,b,l,i⟩ := (middle_side u).ext
    have k := ((shell_face v.dom.oi v.dom.oo v.nested).subset ((Faces.last u).subset hx)).1
    exact i.contDiffAt (b.mem_nhds (l k))
  have f (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) :
      ContinuousAt (loadMap v.G rest.shell rest.shell (μ*q) 2 0) x := by
    simp_rw [show loadMap v.G rest.shell rest.shell (μ*q) 2 0 =
      fun y => -(‖v.G y‖^2 / 2) • ContinuousLinearMap.id ℝ Space from
        funext fun y => first_load rfl rfl v.G (μ*q) 2 y]
    exact (((s x hx).continuousAt.norm.pow 2).div_const (2:ℝ)).neg.smul continuousAt_const
  have i := sheet_int u f c.continuous
  have j := sheet_int u (fun _ hx => continuous_load (s _ hx) h c (μ*q) γ) c.continuous
  rw [response,affine_volume,affine_volume,← mul_add,
    eq_neg_of_add_eq_zero_left (station u c),mul_neg,neg_mul,neg_mul,neg_neg,
    sheet,sheet,flux_rate u.reg,flux_rate u.reg,
    ← integral_const_mul,← integral_add (i.const_mul _) j]
  apply integral_congr_ae
  filter_upwards with y
  simp only [areaRate]
  rw [mul_left_comm (2*d.1),← mul_add,signal_pair]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

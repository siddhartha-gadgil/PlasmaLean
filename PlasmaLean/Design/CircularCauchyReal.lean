/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySmooth
public import PlasmaLean.Design.CircularCauchySymbol

/-! # Local real evolution with analytic matrix coefficients and analytic initial data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

def Evolves (B C : Coefficient) (Y : Plane × ℝ → Space) (p : Plane × ℝ) :=
  fderiv ℝ Y p (0,1) =
    B p.1 (fderiv ℝ Y p ((1,0),0)) + C p.1 (fderiv ℝ Y p ((0,1),0))

theorem evolution {B C : Coefficient} {f : Plane → Space} {x : Plane}
    (hb : AnalyticAt ℝ B x) (hc : AnalyticAt ℝ C x) (hf : AnalyticAt ℝ f x) :
    ∃ Y : Plane × ℝ → Space, (∀ᶠ y in 𝓝 x, Y (y,0) = f y) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ 2 Y p ∧ Evolves B C Y p := by
  obtain ⟨F,a,init⟩ := lift_vector hf
  obtain ⟨A,b,act⟩ := lift_symbol hb hc
  obtain ⟨r,M,h⟩ := data_exists b a
  refine ⟨restrict (solution A F),?_,?_⟩
  · filter_upwards [init] with y hy
    change project (solution A F (embedPoint y,0)) = _
    rw [initial,hy,project_lift]
  have ev : ∀ᶠ p in 𝓝 (x,(0:ℝ)), chart p ∈ ball (embedPoint x,0) (radius r M/8) := by
    have eq : chart (x,0) = (embedPoint x,0) := by
      change (embedPoint x,((0:ℝ) : ℂ)) = _
      simp
    rw [← eq]
    exact (chart.continuous.tendsto _).eventually (ball_mem_nhds _ (by linarith [h.positive]))
  filter_upwards [ev,(continuous_fst.tendsto (x,(0:ℝ))).eventually act] with p hp op
  constructor
  · have d := h.smooth.contDiffAt (isOpen_ball.mem_nhds hp)
    exact project.contDiff.contDiffAt.comp p ((d.restrict_scalars ℝ).comp p chart.contDiff.contDiffAt)
  · obtain ⟨d,e⟩ := h.solve (p := chart p) (ball_subset_ball (by linarith [h.positive]) hp)
    unfold Evolves
    rw [restrict_deriv d,restrict_deriv d,restrict_deriv d]
    have ct : chart (0,1) = (0,1) := by simp [chart,base]
    have ca : chart ((1,0),0) = ((1,0),0) := by simp [chart,base]
    have cu : chart ((0,1),0) = ((0,1),0) := by simp [chart,base]
    rw [ct,ca,cu,e]
    exact op _

end Cauchy

end PlasmaLean.Circular.Construction.Flow

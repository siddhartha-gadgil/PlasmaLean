/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Quadratic magnetic energy under a moving volume element -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology

open MeasureTheory

theorem magnetic_quadratic {Z : ℝ → Space} {Q : Space} {J : ℝ → ℝ}
    (z : Z 0 = 0) (dz : HasDerivAt Z Q 0) (cj : ContinuousAt J 0) (j : J 0 = 1) :
    Tendsto (fun s => J s * ‖Z s‖^2/s^2) (𝓝[≠] 0) (𝓝 (‖Q‖^2)) := by
  have hj : Tendsto J (𝓝[≠] 0) (𝓝 1) := by
    simpa only [j] using cj.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h := hj.mul (dz.tendsto_slope_zero.norm.pow 2)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with s
  simp only [zero_add,z,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Z : ℝ → α → Space} {Q : α → Space} {J : ℝ → α → ℝ} {bound : α → ℝ}

theorem magnetic_volume
    (point : ∀ᵐ y ∂μ, Z 0 y = 0 ∧ HasDerivAt (fun s => Z s y) (Q y) 0 ∧
      ContinuousAt (fun s => J s y) 0 ∧ J 0 y = 1)
    (meas : ∀ᶠ s in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (fun y => J s y * ‖Z s y‖^2/s^2) μ)
    (dom : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᵐ y ∂μ, ‖J s y * ‖Z s y‖^2/s^2‖ ≤ bound y)
    (ib : Integrable bound μ) :
    Tendsto (fun s => (∫ y, J s y * ‖Z s y‖^2 ∂μ)/s^2) (𝓝[≠] 0) (𝓝 (∫ y, ‖Q y‖^2 ∂μ)) := by
  have lim : ∀ᵐ y ∂μ, Tendsto (fun s => J s y * ‖Z s y‖^2/s^2) (𝓝[≠] 0) (𝓝 (‖Q y‖^2)) := by
    filter_upwards [point] with y h
    exact magnetic_quadratic h.1 h.2.1 h.2.2.1 h.2.2.2
  simpa only [integral_div] using
    tendsto_integral_filter_of_dominated_convergence bound meas dom ib lim

end PlasmaLean.Circular.Construction.Flow.Persist

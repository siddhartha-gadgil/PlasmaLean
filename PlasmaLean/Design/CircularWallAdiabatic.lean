/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved
public import Mathlib.Analysis.Calculus.LHopital

/-! # Adiabatic internal energy at the reference volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology

open MeasureTheory

theorem adiabatic {γ : ℝ} (hg : 1 < γ) (p : ℝ) {J : ℝ → ℝ} {d : ℝ}
    (j : J 0 = 1) (dj : HasDerivAt J d 0) :
    Tendsto (fun s => (p*((J s)^(1-γ)-1)/(γ-1)+p*(J s-1))/s^2) (𝓝[≠] 0)
      (𝓝 (γ*p*d^2/2)) := by
  let f := fun x : ℝ => p*(x^(1-γ)-1)/(γ-1)+p*(x-1)
  let g := fun x : ℝ => p - p*x^(-γ)
  have f1 : f 1 = 0 := by simp [f]
  have g1 : g 1 = 0 := by simp [g]
  have df (x : ℝ) (nz : x ≠ 0) : HasDerivAt f (g x) x := by
    have h := (((Real.hasDerivAt_rpow_const (p := 1-γ) (Or.inl nz)).sub_const 1).const_mul p).div_const (γ-1)
    have a := h.add (((hasDerivAt_id' x).sub_const 1).const_mul p)
    have e : p*((1-γ)*x^(1-γ-1))/(γ-1)+p*1 = g x := by
      rw [show 1-γ-1 = -γ by ring]
      unfold g
      have nz' := (sub_pos.mpr hg).ne'
      field_simp
      ring
    rw [e] at a
    exact a
  have dg : HasDerivAt g (γ*p) 1 := by
    have a := ((Real.hasDerivAt_rpow_const (p := -γ)
      (x := 1) (Or.inl one_ne_zero)).const_mul p).const_sub p
    simpa [g,mul_comm] using a
  have lim : Tendsto (fun x => f x / (x-1)^2) (𝓝[≠] 1) (𝓝 (γ*p/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun x => 2*(x-1))
    · filter_upwards [(eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)).filter_mono
        nhdsWithin_le_nhds] with x hx
      exact df x hx
    · exact Eventually.of_forall fun x => by
        simpa using ((hasDerivAt_id' x).sub_const 1).fun_pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
    · simpa only [f1] using (df 1 one_ne_zero).continuousAt.continuousWithinAt (s := {1}ᶜ)
        |>.tendsto
    · simpa using (show Continuous (fun x : ℝ => (x-1)^2) by fun_prop).continuousWithinAt (x := 1) (s := {1}ᶜ) |>.tendsto
    · have t := (hasDerivAt_iff_tendsto_slope.mp dg).div_const 2
      apply t.congr'
      filter_upwards with x
      rw [slope_def_field,g1,sub_zero,div_div,mul_comm (x-1)]
  let H := Function.update (fun x => f x / (x-1)^2) 1 (γ*p/2)
  have ch : ContinuousAt H 1 := continuousAt_update_same.mpr lim
  have hJ : Tendsto J (𝓝[≠] 0) (𝓝 1) := by
    simpa only [j] using dj.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hh : Tendsto (fun s => H (J s)) (𝓝[≠] 0) (𝓝 (γ*p/2)) := by
    have e : H 1 = γ*p/2 := Function.update_self _ _ _
    rw [← e]
    exact ch.tendsto.comp hJ
  have slope : Tendsto (fun s => (J s-1)/s) (𝓝[≠] 0) (𝓝 d) := by
    apply (hasDerivAt_iff_tendsto_slope.mp dj).congr'
    filter_upwards with x
    rw [slope_def_field,j,sub_zero]
  rw [show γ*p*d^2/2 = γ*p/2*d^2 by ring]
  apply (hh.mul (slope.pow 2)).congr'
  filter_upwards with s
  change H (J s) * ((J s-1)/s)^2 = f (J s)/s^2
  by_cases e : J s = 1
  · simp [e,f1]
  rw [show H (J s) = f (J s)/(J s-1)^2 from Function.update_of_ne e _ _,div_pow,
    ← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr e))]

theorem adiabatic_volume {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {γ : ℝ} (hg : 1 < γ) (p : ℝ) {J : ℝ → α → ℝ} {d bound : α → ℝ}
    (point : ∀ᵐ y ∂ν, J 0 y = 1 ∧ HasDerivAt (fun s => J s y) (d y) 0)
    (meas : ∀ᶠ s in 𝓝[≠] (0:ℝ), AEStronglyMeasurable
      (fun y => (p*((J s y)^(1-γ)-1)/(γ-1)+p*(J s y-1))/s^2) ν)
    (dom : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᵐ y ∂ν,
      ‖(p*((J s y)^(1-γ)-1)/(γ-1)+p*(J s y-1))/s^2‖ ≤ bound y)
    (ib : Integrable bound ν) :
    Tendsto (fun s => (∫ y, (p*((J s y)^(1-γ)-1)/(γ-1)+p*(J s y-1)) ∂ν)/s^2)
      (𝓝[≠] 0) (𝓝 (∫ y, γ*p*(d y)^2/2 ∂ν)) := by
  have lim : ∀ᵐ y ∂ν,
      Tendsto (fun s => (p*((J s y)^(1-γ)-1)/(γ-1)+p*(J s y-1))/s^2)
        (𝓝[≠] 0) (𝓝 (γ*p*(d y)^2/2)) := by
    filter_upwards [point] with y h
    exact adiabatic hg p h.1 h.2
  simpa only [integral_div] using
    tendsto_integral_filter_of_dominated_convergence bound meas dom ib lim

end PlasmaLean.Circular.Construction.Flow.Persist

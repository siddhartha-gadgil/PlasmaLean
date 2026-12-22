/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAdiabatic
public import PlasmaLean.Design.CircularWallMagnetic

/-! # Combined magnetic and adiabatic bulk limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology

open MeasureTheory

theorem bulk_limit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {ν : Measure β} {γ : ℝ} (hg : 1 < γ) (p μ : ℝ)
    {Z : ℝ → α → Space} {Q : α → Space} {J : ℝ → α → ℝ} {bound : α → ℝ}
    {V : ℝ → β → ℝ} {d maj : β → ℝ}
    (point : ∀ᵐ y ∂m, Z 0 y = 0 ∧ HasDerivAt (fun s => Z s y) (Q y) 0 ∧
      ContinuousAt (fun s => J s y) 0 ∧ J 0 y = 1)
    (meas : ∀ᶠ s in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (fun y => J s y * ‖Z s y‖^2/s^2) m)
    (dom : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᵐ y ∂m, ‖J s y * ‖Z s y‖^2/s^2‖ ≤ bound y)
    (ib : Integrable bound m)
    (vol : ∀ᵐ y ∂ν, V 0 y = 1 ∧ HasDerivAt (fun s => V s y) (d y) 0)
    (vm : ∀ᶠ s in 𝓝[≠] (0:ℝ), AEStronglyMeasurable
      (fun y => (p*((V s y)^(1-γ)-1)/(γ-1)+p*(V s y-1))/s^2) ν)
    (vd : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᵐ y ∂ν,
      ‖(p*((V s y)^(1-γ)-1)/(γ-1)+p*(V s y-1))/s^2‖ ≤ maj y)
    (imaj : Integrable maj ν) :
    Tendsto (fun s => ((∫ y, J s y * ‖Z s y‖^2 ∂m) +
      2*μ*(∫ y, (p*((V s y)^(1-γ)-1)/(γ-1)+p*(V s y-1)) ∂ν))/s^2)
      (𝓝[≠] 0) (𝓝 ((∫ y, ‖Q y‖^2 ∂m) + μ*γ*p*(∫ y, (d y)^2 ∂ν))) := by
  have h := (magnetic_volume point meas dom ib).add
    ((adiabatic_volume hg p vol vm vd imaj).const_mul (2*μ))
  rw [integral_div,integral_const_mul (γ*p),show
    2*μ*(γ*p*(∫ y, (d y)^2 ∂ν)/2) = μ*γ*p*(∫ y, (d y)^2 ∂ν) by ring] at h
  apply h.congr'
  filter_upwards with s
  ring

end PlasmaLean.Circular.Construction.Flow.Persist

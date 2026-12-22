/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRealAccumulation
public import PlasmaLean.Design.CircularWallLocalInjective
public import PlasmaLean.Design.CircularWallRealPreserve

/-! # One-sided accumulation at a Diophantine rotation in real area coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

theorem analytic_accumulation {F : Plane → Plane} {α ζ r : ℝ} (pr : 0 < r)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r)) (df : degree F)
    (det : ∀ x ∈ band (fun _ => 0) r, (fderiv ℝ F x).det = 1)
    (eq : ∀ t, F (t,0) = (t+2*π*α,0)) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (τ : ℝ) (pt : 0 < τ) :
    ∃ (β m : ℝ) (Z : ℝ → Plane), Irrational β ∧ (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧ |β-α| < τ ∧ 0 < m ∧
      (∀ t, m ≤ (Z t).2) ∧ LiftCurve F id (fun _ => 0) (2*π*β) τ Z := by
  obtain ⟨s,ps,le,inj⟩ := local_injective pr af df eq det
  have sub : band (fun _ => 0) s ⊆ band (fun _ => 0) r :=
    fun _ h => lt_of_lt_of_le h le
  have an := af.mono sub
  have ar := real_preserve (band_open continuous_const s) an inj (fun x hx => det x (sub hx))
  exact real_accumulation ps an df ar eq pz ha τ pt

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

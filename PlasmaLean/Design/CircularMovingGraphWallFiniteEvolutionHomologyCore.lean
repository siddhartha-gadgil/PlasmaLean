/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologySlice

/-! # The material Jacobian and magnetic trace scale exactly -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

open Drift

namespace Slice

variable (h : Slice φ k P t)
include h

theorem high_J (d : Continuous φ) (hx : 25/32 < φ x) :
    Material.J P t x = a k t ^ 3 := by
  rw [Material.J,h.high_F d hx]
  change LinearMap.det (a k t • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Space]

theorem high_density (d : Continuous φ) (hx : 25/32 < φ x) :
    density (P t) (P t x) = (a k t)⁻¹ ^ 3 := by
  simp only [density,Homeomorph.symm_apply_apply]
  change (Material.J P t x)⁻¹ = _
  rw [h.high_J d hx,inv_pow]

theorem high_flux (d : Continuous φ) (hx : 25/32 < φ x) (B : Space → Space) :
    pushField (P t) B (P t x) = (a k t)⁻¹ ^ 2 • B x := by
  simp only [pushField,Homeomorph.symm_apply_apply]
  change |Material.J P t x|⁻¹ • Material.F P t x (B x) = _
  rw [abs_of_pos (h.positive x),h.high_J d hx,h.high_F d hx]
  change (a k t ^ 3)⁻¹ • a k t • B x = _
  rw [smul_smul]
  congr 1
  have p := h.scale
  field_simp

theorem low_fields (d : Continuous φ) (hx : φ x < 7/32) (B : Space → Space) :
    density (P t) (P t x) = 1 ∧ pushField (P t) B (P t x) = B x := by
  simp only [density,pushField,Homeomorph.symm_apply_apply]
  rw [show fderiv ℝ (P t) x = ContinuousLinearMap.id ℝ Space from h.low_F d hx]
  simp [ContinuousLinearMap.det]

theorem core_state (d : Cut φ D E) (hx : x ∈ closure D) (B : Space → Space) :
    P t x = a k t • x ∧ density (P t) (P t x) = (a k t)⁻¹ ^ 3 ∧
    pushField (P t) B (P t x) = (a k t)⁻¹ ^ 2 • B x := by
  have j : φ x = 1 := d.core hx
  have e : 25/32 < φ x := by rw [j]; norm_num
  exact ⟨(h.high _ e).1,h.high_density d.smooth.continuous e,
    h.high_flux d.smooth.continuous e B⟩

end Slice

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

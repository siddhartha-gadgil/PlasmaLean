/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleEnergy
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleJetFamily
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformPulse

/-! # Magnetic surfaces in an enlarged moving core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

def MovingTransform (L : ℝ) (P : ℝ → Space ≃ₜ Space) (a t : ℝ) :=
  ∀ μ r s : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (pushField (P t) (w.v.field w.H ∘ Dilation.back L))
      {⟨L • w.pair.R,Drift.raised (t*a) (L • w.pair.z),w.u₁.ι,r⟩,
       ⟨L • w.pair.S,Drift.raised (t*a) (L • w.pair.w),w.u₂.ι,s⟩} 0 (1/3)

include pl in
theorem scale_raised (t a : ℝ) (z : ℝ → ℝ → ℝ) :
    L • Drift.raised (L⁻¹*t*a) z = Drift.raised (t*a) (L • z) := by
  funext x y
  simp only [Drift.raised,Pi.smul_apply,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ pl.ne',
    one_mul]

theorem moving_transform (h : Drift.MovingTransform w P a (L⁻¹*t)) :
    MovingTransform w L (path pl P) a t := by
  intro μ r s p
  have j := dilate_transform (h μ r s p) pl
  rw [scale_raised pl,scale_raised pl] at j
  rw [show pushField (path pl P t) (w.v.field w.H ∘ Dilation.back L) =
    pushField (P (L⁻¹*t)) (w.v.field w.H) ∘ Dilation.back L from funext (push_path pl P _ t)]
  exact j

theorem translate (h : ∀ x ∈ closure (core w.v.R w.v.z), P (L⁻¹*t) x =
    x + Drift.rise (L⁻¹*t*a)) :
    ∀ x ∈ closure (Dilation.back L ⁻¹' core w.v.R w.v.z),
      path pl P t x = x + Drift.rise (t*a) := by
  rw [closure_pull pl]
  intro x hx
  rw [path_apply,h _ hx,smul_add,Drift.rise_scale,
    show L • Dilation.back L x = x from smul_inv_smul₀ pl.ne' _,
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ pl.ne',one_mul]

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

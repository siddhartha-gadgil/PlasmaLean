/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyExistence
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformPulse

/-! # Transport of embedded zero-current tori under expansion -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

open Stress

theorem Slice.near (h : Slice φ k P t) (d : Cut φ D E)
    (B : Space → Space) {x : Space} (hx : x ∈ D) :
    (a k t)⁻¹ ^ 2 • (fun y => B ((a k t)⁻¹ • y)) =ᶠ[𝓝 (a k t • x)]
      pushField (P t) B := by
  have g : φ x = 1 := d.core (subset_closure hx)
  have hi : 25/32 < φ x := by rw [g]; norm_num
  have z : Tendsto (fun y : Space => (a k t)⁻¹ • y) (𝓝 (a k t • x)) (𝓝 x) := by
    have c : Continuous (fun y : Space => (a k t)⁻¹ • y) := by fun_prop
    simpa only [inv_smul_smul₀ h.scale.ne'] using c.tendsto (a k t • x)
  filter_upwards [z (d.smooth.continuous.continuousAt.eventually (lt_mem_nhds hi))] with y hy
  have r := h.high_flux d.smooth.continuous hy B
  rw [(h.high _ hy).1,smul_inv_smul₀ h.scale.ne'] at r
  exact r.symm

theorem Slice.current (h : Slice φ k P t) (d : Cut φ D E)
    {U : Set SurfaceData} {m : ℝ} (r : EmbeddedCurrentFreeTransform μ B U 0 m)
    (inc : ∀ s ∈ U, range (torusMap s.R s.z) ⊆ D) :
    EmbeddedCurrentFreeTransform μ (pushField (P t) B) (dilatedSurface (a k t) '' U) 0 m := by
  have f := dilate_family r h.scale
  rw [mul_zero] at f
  have p : 0 < (a k t)⁻¹ ^ 2 := pow_pos (inv_pos.mpr h.scale) _
  apply transform_local (Design.ShapedWallSheet.embeddedCurrentFreeTransform_smul_zero p f)
  rintro _ ⟨s,hs,rfl⟩ z
  simp only [dilatedSurface,torusMap_dilate]
  exact h.near d _ (inc s hs (mem_range_self z))

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

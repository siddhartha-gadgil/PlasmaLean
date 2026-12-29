/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftRotational
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDevice

/-! # Rigid translation carries the marked embedded transform -/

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
namespace Drift

open Stress

variable {μ ι : ℝ} {B : Space → Space} {R z : ℝ → ℝ → ℝ}

variable {D E : Set Space} {φ : Space → ℝ} {a t : ℝ} {P : ℝ → Space ≃ₜ Space}

theorem Slice.push_translate (h : Slice φ (rise a) P t) (d : Cut φ D E)
    (B : Space → Space) {x : Space} (k : x ∈ D) :
    (fun y => B (y - rise (t*a))) =ᶠ[𝓝 (x + rise (t*a))] pushField (P t) B := by
  have f : Continuous (fun y => φ (y - rise (t*a))) :=
    d.smooth.continuous.comp (continuous_id.sub continuous_const)
  have m : (25:ℝ)/32 < φ ((x+rise (t*a)) - rise (t*a)) := by
    rw [add_sub_cancel_right,show φ x = 1 from d.core (subset_closure k)]
    norm_num
  filter_upwards [f.continuousAt.eventually (lt_mem_nhds m)] with y hy
  have u : (P t).symm y = y - rise (t*a) := by
    apply (P t).symm_apply_eq.mpr
    rw [(h.high _ hy).1,rise_scale,sub_add_cancel]
  have g : fderiv ℝ (P t) (y - rise (t*a)) = ContinuousLinearMap.id ℝ Space := by
    rw [(h.high_eq d.smooth.continuous hy).fderiv_eq,
      fderiv_add_const (f:=fun y : Space => y)]
    exact fderiv_id ..
  rw [pushField,u,g]
  simp [ContinuousLinearMap.det]

theorem Slice.current (h : Slice φ (rise a) P t) (d : Cut φ D E)
    {U : Set SurfaceData} {I m : ℝ} (r : EmbeddedCurrentFreeTransform μ B U I m)
    (k : ∀ s ∈ U, range (torusMap s.R s.z) ⊆ D) :
    EmbeddedCurrentFreeTransform μ (pushField (P t) B) (liftSurface (t*a) '' U) I m := by
  apply transform_local (family_rise r (t*a))
  rintro _ ⟨s,hs,rfl⟩ z
  simp only [liftSurface,map_rise]
  exact h.push_translate d _ (k s hs (mem_range_self z))

variable {τ b : ℝ} (w : Device τ b)

def MovingTransform (P : ℝ → Space ≃ₜ Space) (a t : ℝ) :=
  ∀ μ r s : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (pushField (P t) (w.v.field w.H))
      {⟨w.pair.R,raised (t*a) w.pair.z,w.u₁.ι,r⟩,
       ⟨w.pair.S,raised (t*a) w.pair.w,w.u₂.ι,s⟩} 0 (1/3)

theorem moving_transform (h : Slice φ (rise a) P t)
    (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w)) :
    MovingTransform w P a t := by
  intro μ r s p
  have b := h.current d (w.pair.current μ r s p)
  have e := b (by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|j
    · exact w.pair.first
    rw [mem_singleton_iff.mp j]
    exact w.pair.second)
  rw [image_insert_eq,image_singleton] at e
  exact e

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

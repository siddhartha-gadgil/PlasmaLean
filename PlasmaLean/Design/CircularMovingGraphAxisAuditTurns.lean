/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditClock

/-! # Measured angle on either orientation of a toroidal trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

open Fields.VacuumBoozer
open scoped RealInnerProductSpace

variable {B : Space → Space} {V : Set Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- Orientation of the physical azimuth. The transform uses the signed
azimuthal displacement in either direction. -/
def Advances (u : ℝ → ℝ) (v : ℝ) : Prop :=
  (0 < v ∧ StrictMono u ∧ Tendsto u atTop atTop ∧ Tendsto u atBot atBot) ∨
    (v < 0 ∧ StrictAnti u ∧ Tendsto u atTop atBot ∧ Tendsto u atBot atTop)

theorem Advances.turns {u : ℝ → ℝ} {v : ℝ} (h : Advances u v) :
    Tendsto (fun t => |u t|) atTop atTop := by
  rcases h with ⟨_,_,h,_⟩ | ⟨_,_,h,_⟩
  · exact tendsto_abs_atTop_atTop.comp h
  · exact tendsto_abs_atBot_atTop.comp h

theorem Advances.reverse_turns {u : ℝ → ℝ} {v : ℝ} (h : Advances u v) :
    Tendsto (fun t => |u t|) atBot atTop := by
  rcases h with ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩
  · exact tendsto_abs_atBot_atTop.comp h
  · exact tendsto_abs_atTop_atTop.comp h

/-- A uniformly bounded polar-angle error remains negligible after an
arbitrary change of clock, even if the azimuth decreases. -/
theorem signed_reading {Θ : ℝ → ℝ → ℝ} (h : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (ι θ φ : ℝ) {u : ℝ → ℝ} {L : Filter ℝ}
    (hu : Tendsto (fun t => |u t|) L atTop) :
    Tendsto (fun t => (Θ (θ + u t * ι) (φ + u t) - Θ θ φ) / u t) L (𝓝 ι) := by
  obtain ⟨C,k⟩ := h.exists_bound
  have lim : Tendsto (fun t => (C+C) / |u t|) L (𝓝 0) := tendsto_const_nhds.div_atTop hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ lim
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with t ht
  rw [norm_eq_abs,div_sub' (abs_pos.mp ht),abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  convert (abs_sub (Θ (θ + u t * ι) (φ + u t) - (θ + u t * ι)) (Θ θ φ - θ)).trans
    (add_le_add (k _ _) (k _ _)) using 2
  ring_nf

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow

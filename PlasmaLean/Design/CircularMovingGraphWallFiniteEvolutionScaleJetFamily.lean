/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScalePaired

/-! # One speed tolerance on the full range of device dilations -/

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

namespace Scale


open Hyperbolic Interior

variable {L : ℝ} (pl : 0 < L) {D E : Set Space} {I I' : Set ℝ}
    {R : ℝ → Space ≃ₜ Space} {t ε : ℝ} {B F : Space → Space}

variable {T V : ℝ} {P : Space → ℝ → Space ≃ₜ Space}

include pl in
theorem pulse_time (T : ℝ) : MapsTo (fun t => L⁻¹*t) (Icc 0 (L*T)) (Icc 0 T) := by
  intro t ht
  exact ⟨mul_nonneg (inv_pos.mpr pl).le ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (inv_pos.mpr pl).le).trans_eq (inv_mul_cancel_left₀ pl.ne' T)⟩

/-- Simultaneous control at every length scale. The speed tolerance
is chosen before both the speed vector and the vessel size. -/
def UniformPaired (D : Set Space) (B : Space → Space)
    (P : Space → ℝ → Space ≃ₜ Space) (T V : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) V ∧
    ∀ L : ℝ, ∀ pl : 0 < L, Paired (Dilation.back L ⁻¹' D) (B ∘ Dilation.back L)
      (path pl (P c)) (Icc 0 (L*T)) L ε

theorem paired_family (h : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ,
    c ∈ closedBall (0:Space) V ∧ Drift.Paired D B (P c) (Icc 0 T) ε) :
    UniformPaired D B P T V := by
  intro ε p
  obtain ⟨δ,q,k⟩ := h _ p
  refine ⟨δ,q,?_⟩
  intro c hc
  exact ⟨(k _ hc).1,fun _ pl => paired pl (pulse_time pl T) (k _ hc).2⟩

theorem regular_pulse (h : Drift.OpenRegular D E F B R (Icc 0 T)) :
    Drift.OpenRegular (Dilation.back L ⁻¹' D) (Dilation.back L ⁻¹' E)
      (F ∘ Dilation.back L) (B ∘ Dilation.back L) (path pl R) (Icc 0 (L*T)) :=
  open_regular pl (pulse_time pl T) h

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

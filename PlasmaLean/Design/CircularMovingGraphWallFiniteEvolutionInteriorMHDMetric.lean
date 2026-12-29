/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDState

/-! # A global diagonal symmetrizer for the local plasma equations -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

structure Gas (μ p ρ γ : ℝ) : Prop where
  vacuum : 0 < μ
  pressure : 0 < p
  mass : 0 < ρ
  adiabatic : 1 < γ

def acoustic (μ p γ : ℝ) (z : State) : ℝ :=
  μ * p * γ * (clip z)^(γ-2)

def metric (μ p ρ γ : ℝ) : Index → State → ℝ
  | .inl _, z => acoustic μ p γ z
  | .inr (.inl _), z => μ * ρ * clip z
  | .inr (.inr _), _ => 1

theorem acoustic_smooth (μ p γ : ℝ) : ContDiff ℝ ∞ (acoustic μ p γ) :=
  contDiff_iff_contDiffAt.mpr fun z => contDiffAt_const.mul
    (clip_smooth.contDiffAt.rpow contDiffAt_const (clip_pos z).ne')

theorem metric_smooth (μ p ρ γ : ℝ) (i : Index) : ContDiff ℝ ∞ (metric μ p ρ γ i) := by
  rcases i with _ | _ | _
  · exact acoustic_smooth μ p γ
  · exact contDiff_const.mul clip_smooth
  exact contDiff_const

variable (gas : Gas μ p ρ γ)
include gas

theorem lower_metric : ∃ c > (0:ℝ), ∀ i z, c ≤ metric μ p ρ γ i z := by
  let I := Icc (1/2 : ℝ) 2
  have h : ContinuousOn (fun t : ℝ => t^(γ-2)) I :=
    fun t ht => (continuousAt_id.rpow_const (Or.inl
      (ne_of_gt ((show (0:ℝ) < 1/2 by norm_num).trans_le ht.1)))).continuousWithinAt
  obtain ⟨r,j,m⟩ := isCompact_Icc.exists_isMinOn (show I.Nonempty from
    ⟨1,by norm_num [I]⟩) h
  have a := gas.vacuum
  have b := gas.pressure
  have d := gas.mass
  have e := zero_lt_one.trans gas.adiabatic
  have f := Real.rpow_pos_of_pos ((show (0:ℝ) < 1/2 by norm_num).trans_le j.1) (γ-2)
  refine ⟨min (μ*p*γ*r^(γ-2)) (min (μ*ρ*(1/2)) 1),by positivity,?_⟩
  rintro (_|_|_) z
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (m (clip_mem z)) (by positivity))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (clip_mem z).1 (by positivity)))
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem metric_pos (i : Index) (z : State) : 0 < metric μ p ρ γ i z := by
  obtain ⟨_,d,b⟩ := lower_metric gas
  exact d.trans_le (b i z)

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

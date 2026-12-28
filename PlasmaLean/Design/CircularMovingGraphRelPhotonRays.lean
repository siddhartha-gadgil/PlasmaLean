/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonEmpty

/-! # Finite-speed photon return along rays with initially zero intensity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Radiation


open scoped Interval

/-- Frequencies and directions are carried by the index space. The
source j is energy per initial electron per unit time. The kernel
combines directional emission weight, survival along the incoming
ray, and the absorption rate at the observer. -/
structure Rays (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) where
  v : Ω → Space
  speed : ∀ ξ, ‖v ξ‖ ≤ SI.light
  K : ℝ → ℝ → Space → Ω → ℝ
  cap : Ω → ℝ
  finite : Integrable cap ν
  nonneg : ∀ ξ, 0 ≤ cap ξ
  bound : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc 0 t, ∀ z ξ, |K t u z ξ| ≤ cap ξ

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (q : Rays Ω ν) {t u J : ℝ} {z y : Space}

/-- The point on the past ray at emission time u. -/
def back (t u : ℝ) (z : Space) (ξ : Ω) := z - (t-u) • q.v ξ

theorem causal (ξ : Ω) (h : u ∈ Icc 0 t) :
    dist (back q t u z ξ) z ≤ t * SI.light := by
  rw [back,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
  exact mul_le_mul (sub_le_self _ h.1) (q.speed ξ) (norm_nonneg _) (h.1.trans h.2)

/-- This integral has no term for a field present at time zero. -/
def absorbed (j : ℝ → Space → ℝ) (t : ℝ) (z : Space) :=
  ∫ ξ, (∫ u in (0:ℝ)..t, q.K t u z ξ * j u (back q t u z ξ)) ∂ν

/-- A local estimate. No bounds on sources outside the past cone are
needed. The majorant may be unbounded as a function of frequency. -/
theorem absorbed_le {j : ℝ → Space → ℝ} (h : t ∈ Icc (0:ℝ) 10)
    (a : ∀ u ∈ Icc 0 t, ∀ ξ, |j u (back q t u z ξ)| ≤ J) :
    |absorbed q j t z| ≤ ((∫ ξ, q.cap ξ ∂ν) * J) * t := by
  rw [absorbed,← Real.norm_eq_abs,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((q.finite.mul_const J).mul_const t) ?_
  filter_upwards with ξ
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=q.cap ξ*J) ?_).trans ?_
  · intro u hu
    have k : u ∈ Icc 0 t := by
      rw [uIoc_of_le h.1] at hu
      exact Ioc_subset_Icc_self hu
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (q.bound t h u k z ξ) (a u k ξ) (abs_nonneg _) (q.nonneg _)
  simp [abs_of_nonneg h.1]

end Radiation

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

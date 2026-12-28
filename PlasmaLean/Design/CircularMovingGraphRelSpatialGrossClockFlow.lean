/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockSource

/-! # Reservoir differences recover the actual signed production -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {f : ℝ × Space → ℝ}

theorem Rates.int (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (c : Continuous f) : IntervalIntegrable (value D f (gain S)) volume a b := by
  rw [intervalIntegrable_iff,uIoc_of_le hab]
  exact (r.weighted ha hb c).integral_prod_left

theorem Rates.integral (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (c : Continuous f) :
    ∫ z, f z ∂packet D S a b = ∫ t in a..b, value D f (gain S) t := by
  rw [packet,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z : ℝ × Space => S z.1 z.2) from r.meas).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le hab]
  refine Eq.trans ?_ (integral_prod _ (r.weighted ha hb c))
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul,mul_comm,ENNReal.toReal_ofReal']
  rfl

theorem Rates.signed (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (c : Continuous f) :
    (∫ t in a..b, value D f (gain S) t) - (∫ t in a..b, value D f (gain (-S)) t) =
    ∫ t in a..b, value D f S t := by
  have p := r.weighted ha hb c
  have q := r.neg.weighted ha hb c
  unfold slab at p q
  unfold value
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab,← integral_prod _ p,← integral_prod _ q,
    ← integral_sub p q,integral_prod _ (p.sub' q)]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  simp only [gain,Pi.neg_apply,← mul_sub]
  rcases le_total 0 (S t x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,zero_sub,neg_neg]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

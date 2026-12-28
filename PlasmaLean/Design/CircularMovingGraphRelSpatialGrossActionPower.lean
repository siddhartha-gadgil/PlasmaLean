/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionTime

/-! # Reconciling centered and ordinary kinetic action -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

/-- Squared speed of the density-weighted velocity. It need not
coincide with the microscopic second velocity moment. -/
def bulk (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (p : ℝ × Space) :=
  barycentre (ρ p.1 p.2) (J p.1 p.2)

def kinetic (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) (x : Space) :=
  ‖bulk ρ J (t,x)‖^2 * ρ t x

def power (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) :=
  ∫ x in D, kinetic ρ J t x

theorem Data.bulk_meas (e : Data D W A M ρ S J) : Measurable (bulk ρ J) :=
  e.density.inv.smul e.law.current

theorem Data.kinetic_meas (e : Data D W A M ρ S J) :
    Measurable (Function.uncurry (kinetic ρ J)) :=
  (e.bulk_meas.norm.pow_const 2).mul e.density

theorem Data.kinetic_cap (e : Data D W A M ρ S J) (ht : t ∈ I) :
    ∀ᵐ x ∂volume.restrict D, ‖kinetic ρ J t x‖ ≤ SI.light^2 * M := by
  filter_upwards [e.causal ht,e.bound ht] with x k j
  rw [kinetic,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (causal_factor k).2 2)
    j (norm_nonneg _) (sq_nonneg _)

theorem Data.power_int (e : Data D W A M ρ S J) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (power D ρ J) volume a b :=
  uniform_int e.region.reg e.kinetic_meas (fun _ h => e.kinetic_cap h) ha hb

theorem Data.mass_int (e : Data D W A M ρ S J) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun t => ∫ x in D, ρ t x) volume a b :=
  uniform_int e.region.reg e.density (fun _ h => e.bound h) ha hb

theorem Data.remove_center (e : Data D W A M ρ S J) (ht : t ∈ I) :
    deficit D ρ J t + SI.light^2 * (∫ x in D, ρ t x) = power D ρ J t := by
  have i : IntegrableOn (ρ t) D :=
    IntegrableOn.of_bound e.region.reg.bd.measure_lt_top (e.law.density t ht).1.aestronglyMeasurable
      _ (e.bound ht)
  rw [deficit,power,← integral_const_mul,← integral_add (e.space_debt ht) (i.const_mul _)]
  apply integral_congr_ae
  filter_upwards [e.causal ht] with x k
  rw [debt,residual_exact k,sub_mul,sub_add_cancel]
  rfl

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

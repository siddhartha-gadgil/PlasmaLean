/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionExtend

/-! # Jointly measurable densities and local kinetic budgets -/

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


/-- The action involves both density and flux. We use a jointly
measurable density, as supplied by each capped SI channel. -/
structure Data (D W A : Set Space) (M : ℝ)
    (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop extends
    Current.Evolution D W A M ρ S J where
  density : Measurable (Function.uncurry ρ)

def debt (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) (x : Space) :=
  residual (ρ t x,J t x)

def deficit (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) :=
  ∫ x in D, debt ρ J t x

variable (e : Data D W A M ρ S J)

theorem Data.causal (ht : t ∈ I) (e : Data D W A M ρ S J) :
    ∀ᵐ x ∂volume.restrict D, ‖J t x‖ ≤ SI.light * ρ t x :=
  ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.speed t ht)

theorem Data.bound (ht : t ∈ I) (e : Data D W A M ρ S J) :
    ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M :=
  ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.density t ht).2

theorem Data.debt_measurable (e : Data D W A M ρ S J) : Measurable (Function.uncurry (debt ρ J)) :=
  residual_continuous.measurable.comp (e.density.prodMk e.law.current)

theorem Data.debt_bound (ht : t ∈ I) (e : Data D W A M ρ S J) :
    ∀ᵐ x ∂volume.restrict D, ‖debt ρ J t x‖ ≤ SI.light^2 * M := by
  filter_upwards [e.causal ht,e.bound ht] with x q h
  rw [debt,Real.norm_eq_abs,abs_of_nonpos (residual_nonpos q),residual_exact q]
  rw [Real.norm_of_nonneg (causal_mass q)] at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg SI.light),
    mul_nonneg (sq_nonneg ‖barycentre (ρ t x) (J t x)‖) (causal_mass q)]

theorem uniform_int {w : ℝ → Space → ℝ} {L : ℝ} (d : Regular D)
    (m : Measurable (Function.uncurry w))
    (k : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, ‖w t x‖ ≤ L)
    (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun t => ∫ x in D, w t x) volume a b := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (StronglyMeasurable.integral_prod_right m.stronglyMeasurable).aestronglyMeasurable
    (volume.real D * L)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [← smul_eq_mul,← setIntegral_const]
  exact norm_integral_le_of_norm_le
    (integrableOn_const (C:=L) (d.bd.measure_lt_top (μ:=volume)).ne)
    (k _ (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)))

theorem Data.time_debt (e : Data D W A M ρ S J) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (deficit D ρ J) volume a b :=
  uniform_int e.region.reg e.debt_measurable (fun _ h => e.debt_bound h) ha hb

theorem Data.space_debt (e : Data D W A M ρ S J) (ht : t ∈ I) :
    IntegrableOn (debt ρ J t) D :=
  IntegrableOn.of_bound e.region.reg.bd.measure_lt_top
    (e.debt_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    _ (e.debt_bound ht)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

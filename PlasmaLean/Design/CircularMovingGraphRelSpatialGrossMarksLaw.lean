/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksSpeed

/-! # A measurable distribution of species and momentum at each site -/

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

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment


abbrev Cloud := ℝ × Space → Measure Mark

/-- A phase law, unnormalized so that its mass is the given spatial
density. Joint measurability is stated directly for all Borel events
whose membership can depend on time, space and the mark. -/
structure Law (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (L : Cloud) : Prop where
  joint : ∀ A : Set ((ℝ × Space) × Mark), MeasurableSet A →
    Measurable (fun z => L z (Prod.mk z ⁻¹' A))
  finite : ∀ z, IsFiniteMeasure (L z)
  mass : ∀ z, (L z).real univ = ρ z.1 z.2
  mean : ∀ z, (∫ m, transportVelocity m ∂L z) = J z.1 z.2
  diffuse : ∀ z v, L z {m | transportVelocity m = v} = 0

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}

theorem Law.meas (h : Law ρ J L) : Measurable L := by
  apply Measure.measurable_of_measurable_coe
  intro A a
  exact h.joint (Prod.snd ⁻¹' A) (a.preimage measurable_snd)

theorem Law.real_mass (h : Law ρ J L) (z : ℝ × Space) :
    ENNReal.ofReal (ρ z.1 z.2) = L z univ := by
  let := h.finite z
  rw [← h.mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Law.integrable (h : Law ρ J L) (z : ℝ × Space) :
    Integrable transportVelocity (L z) := by
  let := h.finite z
  exact (integrable_const SI.light).mono'
    measurable_transportVelocity.aestronglyMeasurable (ae_of_all _ speed_cap)

/-- This conditional measure has mass one on occupied sites. In
vacuum it is set to zero, giving no spurious observations. -/
def conditional (L : Cloud) (z : ℝ × Space) := (L z univ)⁻¹ • L z

theorem Law.conditional_joint (h : Law ρ J L) {A : Set ((ℝ × Space) × Mark)}
    (a : MeasurableSet A) :
    Measurable (fun z => conditional L z (Prod.mk z ⁻¹' A)) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp h.meas).inv.mul (h.joint A a)

theorem Law.probability (h : Law ρ J L) (p : 0 < ρ z.1 z.2) :
    IsProbabilityMeasure (conditional L z) := by
  let := h.finite z
  have a : L z univ ≠ 0 := by rw [← h.real_mass]; exact (ENNReal.ofReal_pos.mpr p).ne'
  constructor
  rw [conditional,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel a (measure_ne_top _ _)]

theorem Law.expected (h : Law ρ J L) (z : ℝ × Space) :
    (∫ m, transportVelocity m ∂conditional L z) = bulk ρ J z := by
  rw [conditional,integral_smul_measure,h.mean,ENNReal.toReal_inv,bulk,barycentre,
    ← h.mass,measureReal_def]

theorem Law.not_single (h : Law ρ J L) (z : ℝ × Space) (v : Space) :
    conditional L z {m | transportVelocity m = v} = 0 := by
  rw [conditional,smul_apply,h.diffuse,smul_zero]

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

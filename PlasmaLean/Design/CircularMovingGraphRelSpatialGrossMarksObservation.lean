/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksMixture

/-! # Exact recovery of the one-time phase observations -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem Law.restore (k : Law ρ J L) (z : ℝ × Space) (U : Set Mark) :
    ENNReal.ofReal (ρ z.1 z.2) * conditional L z U = L z U := by
  let := k.finite z
  rw [k.real_mass,conditional,smul_apply,smul_eq_mul]
  by_cases a : L z univ = 0
  · rw [a,zero_mul,Measure.measure_univ_eq_zero.mp a]
    rfl
  rw [← mul_assoc,ENNReal.mul_inv_cancel a (measure_ne_top _ _),one_mul]

theorem Law.sample_meas (k : Law ρ J L) (t : ℝ) {U : Set (Space × Mark)}
    (a : MeasurableSet U) :
    Measurable (fun x : Space => conditional L (t,x) (Prod.mk x ⁻¹' U)) := by
  let V := (fun p : (ℝ × Space) × Mark => (p.1.2,p.2)) ⁻¹' U
  have m : MeasurableSet V := a.preimage (measurable_fst.snd.prodMk measurable_snd)
  exact (k.conditional_joint m).comp (measurable_const.prodMk measurable_id)

/-- Every joint test of position, species and momentum at any
specified instant has the original phase mass. -/
def Samples (D : Set Space) (L : Cloud) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space) :=
  ∀ t ∈ I, ∀ U : Set (Space × Mark), MeasurableSet U →
    (∫⁻ y in present B E t, conditional L (t,X y t) (Prod.mk (X y t) ⁻¹' U) ∂μ)
      = ∫⁻ x in D, L (t,x) (Prod.mk x ⁻¹' U)

theorem Law.samples (k : Law ρ J L) (h : SpatialLaw D ρ S μ B E X) :
    Samples D L μ B E X := by
  intro t ht U a
  have m := k.sample_meas t a
  have n : Measurable (fun x => ENNReal.ofReal (ρ t x)) := by
    have l := (Measure.measurable_coe MeasurableSet.univ).comp
      (k.meas.comp (measurable_const (a:=t) |>.prodMk (measurable_id (α:=Space))))
    convert l using 1
    ext x
    exact k.real_mass (t,x)
  rw [← lintegral_map m (slice_meas h t),occupants h ht,stock,
    lintegral_withDensity_eq_lintegral_mul _ n m]
  exact lintegral_congr fun x => k.restore (t,x) _

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

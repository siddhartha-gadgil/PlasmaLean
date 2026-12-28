/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionActive

/-! # The measured work of the bulk velocity against the path current -/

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

theorem Data.slab_causal (e : Data D W A M ρ S J) :
    ∀ᵐ z ∂Current.slab (volume.restrict D) 10, ‖J z.1 z.2‖ ≤ SI.light*ρ z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le e.law.current.norm (measurable_const.mul e.density))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact e.causal ⟨ht.1.le,ht.2⟩

theorem Data.pairing (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (r : Matches D J μ X) :
    (∫ p, ⟪bulk ρ J (observedAt X p),pathSpeed X p⟫ ∂population μ B E) =
      ∫ z, ⟪bulk ρ J z,J z.1 z.2⟫ ∂Current.slab (volume.restrict D) 10 := by
  apply test_agree e.bulk_meas (observedAt_meas h) (velocity h)
    (velocity_int h (t:=10) Clock.finish.property).integrableOn (e.bulk_bound h)
    measurable_id e.law.current (e.current_int (t:=10) Clock.finish.property)
    (e.slab_causal.mono fun _ k => (causal_factor k).2)
  intro C c
  rw [Measure.restrict_restrict (c.preimage (observedAt_meas h)),inter_comm]
  exact e.represents h r C c

theorem Data.kinetic_int (e : Data D W A M ρ S J) :
    Integrable (Function.uncurry (kinetic ρ J)) (Current.slab (volume.restrict D) 10) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact e.region.reg.bd.measure_lt_top⟩
  let := finite_slab (μ:=volume.restrict D)
  apply (integrable_const (SI.light^2 * M)).mono' e.kinetic_meas.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le e.kinetic_meas.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact e.kinetic_cap ⟨ht.1.le,ht.2⟩

theorem Data.work (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (r : Matches D J μ X) :
    (∫ p, ⟪bulk ρ J (observedAt X p),pathSpeed X p⟫ ∂population μ B E) =
      ∫ t in 0..10, power D ρ J t := by
  rw [e.pairing h r,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10)]
  refine Eq.trans (integral_congr_ae ?_) (integral_prod _ e.kinetic_int)
  filter_upwards [e.slab_causal] with z hz
  change ⟪bulk ρ J z,J z.1 z.2⟫ = ‖bulk ρ J z‖^2 * ρ z.1 z.2
  have k : ρ z.1 z.2 • bulk ρ J z = J z.1 z.2 := (causal_factor hz).1
  rw [mul_comm,← real_inner_self_eq_norm_sq,← real_inner_smul_right,k]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

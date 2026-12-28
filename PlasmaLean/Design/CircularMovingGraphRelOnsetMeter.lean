/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetPrice

/-! # Integrating spatially resolved auxiliary power at the time of use -/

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


namespace Booster

open Grey PhotonCost

variable {S : Set Space}

/-- Power in watts in the intersection of the heated region S and a
measurement cut D. The energy is supplied per initial core electron. -/
def watts (m : Medium) (q : ℝ) (S D : Set Space) (t : ℝ) :=
  (10^20*Fusion.keV) * ∫ z in D ∩ S, m.boost q t z

variable (m : Medium) (q : ℝ)

theorem watts_cont (bd : Bornology.IsBounded S) (D : Set Space) :
    Continuous (watts m q S D) := by
  have sub : Bornology.IsBounded (D ∩ S) := bd.subset inter_subset_right
  have c := continuous_parametric_integral_of_continuous
    (μ:=volume.restrict (D ∩ S)) (m.continuous_boost q) sub.isCompact_closure
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure] at c
  exact continuous_const.mul c

def power (bd : Bornology.IsBounded S) (D : Set Space) : PulseRate 10 :=
  ⟨_,(watts_cont m q bd D).intervalIntegrable 0 10⟩

theorem rate (bd : Bornology.IsBounded S) (D : Set Space) (t : ℝ) :
    (power m q bd D).rate t = watts m q S D t := rfl

theorem total (bd : Bornology.IsBounded S) (D : Set Space) {t : ℝ} (h : 0 ≤ t) :
    (power m q bd D).total t = 10^20*Fusion.keV * ∫ z in D ∩ S, m.energyBoost q t z := by
  change (∫ s in (0:ℝ)..t, 10^20*Fusion.keV * ∫ z in D ∩ S, m.boost q s z) = _
  have r : Bornology.IsBounded (D ∩ S) := bd.subset inter_subset_right
  have i := (m.continuous_boost q).continuousOn.integrableOn_compact
    (μ:=(volume : Measure ℝ).prod (volume : Measure Space))
    ((isCompact_Icc (a:=0) (b:=t)).prod r.isCompact_closure)
  have j := i.mono_set (prod_mono Ioc_subset_Icc_self subset_closure)
  rw [IntegrableOn,← Measure.prod_restrict] at j
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le h,
    integral_integral_swap j]
  simp only [Medium.energyBoost,intervalIntegral.integral_of_le h]

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

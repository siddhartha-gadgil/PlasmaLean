/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFubini

/-! # Path lifetime and measured occupation have the same mass -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {F : Probe} {s r : ℝ}

def age (u : Code) := endAt u - beginAt u

theorem Basic.age_int (q : Basic D y i h μ) : Integrable age μ := by
  let := q.finite
  have b : Measurable age := end_meas.sub begin_meas
  apply Integrable.of_bound b.aestronglyMeasurable 10
  filter_upwards [q.paths] with u w
  rw [age,Real.norm_of_nonneg (sub_nonneg.mpr w.order)]
  exact (sub_le_self _ w.first.1).trans w.last.2

theorem Basic.occupancy (q : Basic D y i h μ) :
    (phaseLaw D (cloud y i h)).real univ = Windows.occupancy D y i h := by
  have m : Measurable (fun z : Event => (y.u i).moment h z.1 z.2) :=
    ((y.u i).parts q.regular).meas_mean
  have n (z : Event) : 0 ≤ (y.u i).moment h z.1 z.2 := by
    rw [← (weighted_law y i q.regular q.positive).mass]
    exact ENNReal.toReal_nonneg
  have b := congrArg (fun r : Measure Event => r univ)
    (Tree.phase_site (D:=D) (y:=y) (i:=i) q.regular q.positive)
  simp only [Measure.fst_apply MeasurableSet.univ,preimage_univ,Clock.packet,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at b
  rw [measureReal_def,b,Windows.occupancy,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ n) m.aestronglyMeasurable]

theorem Basic.duration (q : Basic D y i h μ) :
    (∫ u, age u ∂μ) = Windows.occupancy D y i h := by
  let := q.finite
  have k := congrArg (fun r : Measure Event => r univ) q.phase_site
  simp only [Measure.fst_apply MeasurableSet.univ,Measure.map_apply site_meas MeasurableSet.univ,
    preimage_univ] at k
  have j := active_fubini q.paths (measurable_const (a:=(1:ℝ)))
    (B:=1) (fun _ => by simp)
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,integral_const] at j
  rw [← q.occupancy,measureReal_def,k]
  exact j.symm

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

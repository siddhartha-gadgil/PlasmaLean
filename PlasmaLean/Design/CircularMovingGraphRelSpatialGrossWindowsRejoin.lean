/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsExcess

/-! # Spatial stocks and the common endpoint exchange measure -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

theorem Resolution.live (r : Resolution i δ S h g) (D : Set Space) (y : SI.System W) (t : ℝ) :
    ∑ v ∈ S, Clock.live D ((y.u i).moment (g v)) t = Clock.live D ((y.u i).moment h) t := by
  have m (v : Space) (hv : v ∈ S) : Measurable ((y.u i).moment (g v) t) :=
    ((y.u i).parts (r.smooth v hv)).meas_mean.comp (measurable_const.prodMk measurable_id)
  ext U hu
  rw [sum_apply]
  simp only [Clock.live,Measure.map_apply measurable_prodMk_left hu,
    stock,withDensity_apply _ (hu.preimage measurable_prodMk_left)]
  rw [← lintegral_finsetSum S (fun v hv => (m v hv).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards with x
  have n (v : Space) (hv : v ∈ S) : 0 ≤ (y.u i).moment (g v) t x :=
    ((weighted_law y i (r.smooth v hv) (r.nonneg v hv)).mass (t,x)) ▸ measureReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg n,r.density]

def exchange (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Finset Space)
    (g : Space → Space → ℝ) :=
  Clock.packet D (fun t x => excess S (fun v => transfer y i (g v) t x)) 0 10

theorem Resolution.gains (r : Resolution i δ S h g) (D : Set Space) (y : SI.System W) :
    ∑ v ∈ S, Clock.packet D (transfer y i (g v)) 0 10 =
      Clock.packet D (transfer y i h) 0 10 + exchange D y i S g :=
  packets D S (fun v => transfer y i (g v))
    (fun v hv => ((y.u i).forces (r.smooth v hv)).meas_mean) (r.source y)

theorem Resolution.losses (r : Resolution i δ S h g) (D : Set Space) (y : SI.System W) :
    ∑ v ∈ S, Clock.packet D (-transfer y i (g v)) 0 10 =
      Clock.packet D (-transfer y i h) 0 10 + exchange D y i S g := by
  have m (v : Space) (hv : v ∈ S) : Measurable (Function.uncurry (-transfer y i (g v))) :=
    ((y.u i).forces (r.smooth v hv)).meas_mean.neg
  have e (t : ℝ) (x : Space) : ∑ v ∈ S, (-transfer y i (g v)) t x = (-transfer y i h) t x := by
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,r.source]
  rw [packets D S _ m e]
  simp only [Pi.neg_apply,excess_neg,exchange]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

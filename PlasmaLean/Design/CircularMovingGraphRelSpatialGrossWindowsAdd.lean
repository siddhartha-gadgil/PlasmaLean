/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsPartition

/-! # Reconstruction of density, flux and the Borel momentum measure -/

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

theorem Resolution.density (r : Resolution i δ S h g) (y : SI.System W) (t : ℝ) (x : Space) :
    ∑ v ∈ S, (y.u i).moment (g v) t x = (y.u i).moment h t x := by
  unfold Capped.moment PhaseMoment.mean
  rw [← integral_finsetSum _ (fun v hv => ((y.u i).parts (r.smooth v hv)).slice t x)]
  simp only [part,← Finset.sum_mul,r.sum]

theorem Resolution.flux (r : Resolution i δ S h g) (y : SI.System W) (t : ℝ) (x : Space) :
    ∑ v ∈ S, flow y i (g v) t x = flow y i h t x := by
  unfold flow PhaseMoment.mean
  rw [← integral_finsetSum _ (fun v hv => ((y.u i).flows (r.smooth v hv)).slice t x)]
  simp only [Cuts.transport,← Finset.sum_smul,← Finset.sum_mul,r.sum]

theorem Resolution.measure (r : Resolution i δ S h g) (y : SI.System W) (z : ℝ × Space) :
    ∑ v ∈ S, cloud y i (g v) z = cloud y i h z := by
  ext U hu
  have m (v : Space) (hv : v ∈ S) : Measurable (part (y.u i).f (g v) z.1 z.2) :=
    ((y.u i).parts (r.smooth v hv)).meas.comp (measurable_const.prodMk measurable_id)
  rw [sum_apply]
  simp only [cloud,tagged,Measure.map_apply measurable_prodMk_left hu,
    capMass,withDensity_apply _ (hu.preimage measurable_prodMk_left)]
  rw [← lintegral_finsetSum S (fun v hv => (m v hv).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ((y.u i).bd z.1 z.2)] with p hp
  have n (v : Space) (hv : v ∈ S) : 0 ≤ part (y.u i).f (g v) z.1 z.2 p :=
    mul_nonneg (r.nonneg v hv p) hp.1.1
  rw [← ENNReal.ofReal_sum_of_nonneg n]
  simp only [part,← Finset.sum_mul,r.sum]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

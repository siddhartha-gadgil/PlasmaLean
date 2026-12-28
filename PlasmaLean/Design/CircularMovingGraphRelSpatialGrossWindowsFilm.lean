/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsTransfer

/-! # Joint observations on a finite family of momentum histories -/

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

/-- A family of physical-time histories for one velocity window.
Its endpoints include the transfers through this window. -/
structure Segments (D : Set Space) (y : SI.System W) (i : Fin 4) (w : Space → ℝ)
    (v : Space) (δ : ℝ) where
  Y : Type
  [meas : MeasurableSpace Y]
  μ : Measure Y
  B : Y → ℝ
  E : Y → ℝ
  X : Y → ℝ → Space
  lift : Marks.Lift D ((y.u i).moment w) (transfer y i w) (flow y i w) (cloud y i w) μ B E X
  close : ∀ᵐ u ∂μ, Follows (cloud y i w) v δ (B u) (E u) (X u)

attribute [instance] Segments.meas

theorem Localized.nonempty (l : Localized D y i w v δ) : Nonempty (Segments D y i w v δ) := by
  obtain ⟨Y,m,μ,B,E,X,k,r⟩ := l
  exact ⟨⟨Y,μ,B,E,X,k,r⟩⟩

def Segments.observe (a : Segments D y i w v δ) (t : ℝ) (U : Set (Space × Mark)) :=
  ∫⁻ u in present a.B a.E t, conditional (cloud y i w) (t,a.X u t)
    (Prod.mk (a.X u t) ⁻¹' U) ∂a.μ

theorem Resolution.observations (r : Resolution i δ S h g)
    (a : ∀ v : S, Segments D y i (g v) v δ)
    {t : ℝ} (ht : t ∈ I) {U : Set (Space × Mark)} (hu : MeasurableSet U) :
    ∑ v : S, (a v).observe t U = ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U) := by
  have b : MeasurableSet ((fun z : (ℝ × Space) × Mark => (z.1.2,z.2)) ⁻¹' U) :=
    hu.preimage (measurable_fst.snd.prodMk measurable_snd)
  have m (v : S) (_ : v ∈ Finset.univ) :
      Measurable (fun x => cloud y i (g v) (t,x) (Prod.mk x ⁻¹' U)) :=
    ((a v).lift.law.joint _ b).comp (measurable_const.prodMk measurable_id)
  simp only [Segments.observe,fun v => (a v).lift.samples t ht U hu]
  rw [← lintegral_finsetSum _ m]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [Finset.sum_coe_sort S (fun v => cloud y i (g v) (t,x) (Prod.mk x ⁻¹' U)),
    ← sum_apply,r.measure]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

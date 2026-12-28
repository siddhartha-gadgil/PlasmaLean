/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockHit

/-! # Measurable first-exit events and the exact end cohorts -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- Both measured events used in the first-exit bounds are measurable
for every open cut. No modification of the trajectories is necessary. -/
theorem SpatialLaw.measurable_exits (h : SpatialLaw D ρ S μ B E X) (o : IsOpen A) :
    (∀ a ∈ I, MeasurableSet {y | B y ≤ a ∧ a ≤ E y ∧ exited A a (X y)}) ∧
    (∀ T : Set ℝ, MeasurableSet T → MeasurableSet {y | B y ∈ T ∧ exited A (B y) (X y)}) := by
  constructor
  · intro a ha
    exact (measurableSet_le h.birth measurable_const).inter
      ((measurableSet_le measurable_const h.stop).inter
        (h.exit_meas o measurable_const (fun _ => ha)))
  intro T m
  exact (m.preimage h.birth).inter (h.exit_meas o h.birth (fun y => (h.motion y).first))

theorem SpatialLaw.stops (h : SpatialLaw D ρ S μ B E X)
    {T : Set ℝ} (m : MeasurableSet T) (u : MeasurableSet A) :
    μ {y | E y ∈ T ∧ X y (E y) ∈ A} =
      live D ρ 10 (T ×ˢ A) + packet D (-S) 0 10 (T ×ˢ A) := by
  have l : Measurable (fun y => (E y,X y (E y))) :=
    h.stop.prodMk (h.joint.comp (h.stop.prodMk measurable_id))
  rw [← add_apply,← h.ends,Measure.map_apply l (m.prod u)]
  rfl

theorem off_live (D : Set Space) (ρ : ℝ → Space → ℝ)
    {T : Set ℝ} (m : MeasurableSet T) (u : MeasurableSet A) (n : t ∉ T) :
    live D ρ t (T ×ˢ A) = 0 := by
  rw [live,Measure.map_apply (show Measurable (fun x : Space => (t,x)) by fun_prop) (m.prod u)]
  simp [n]

theorem no_packet (D : Set Space) (h : ∀ t ∈ I, ∀ x, S t x ≤ 0) :
    packet D S 0 10 = 0 := by
  refine Eq.trans ?_ (show (slab D 0 10).withDensity 0 = 0 from withDensity_zero)
  apply withDensity_congr_ae
  have k : ∀ᵐ z ∂slab D 0 10, z.1 ∈ I := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ (fun _ => Ioc_subset_Icc_self ht)
  exact k.mono fun z hz => ENNReal.ofReal_of_nonpos (h z.1 hz z.2)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

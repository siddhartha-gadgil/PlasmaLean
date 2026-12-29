/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedSample

/-! # A physical trajectory census at every cutoff and observation time -/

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

end Gross.Tree

namespace Dilute

open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Kinetic Kinetic.Joint Restart.Dilated

variable {τ b c a : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

set_option synthInstance.maxSize 256

variable {w : Sample d x y a α draw}
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    {X : Measure Book} {U : Fin 3 → I → Enlarged → ℝ} {z : Restart.Arc} {H : Measure Restart.Run}


/-- A census of the same tagged observer. The instantaneous population
includes the conversion instant, and consequently the complementary
count uses strict departure. -/
def Sample.Census (w : Sample d x y a α draw)
    (u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α)
    (H : Measure Restart.Run) : Prop :=
  let κ := a^2
  let μ := Restart.Dilated.law κ H
  let rate := conversion d.a.p w.run.cells
  let stock := physicalStock κ w.plan.E u.aSystem 3
  MeasurePreserving (Function.uncurry (phaseAt κ)) (liveTime κ μ) stock ∧
  (events κ rate μ).map (Function.uncurry (phaseAt κ)) =
    (μ.restrict (converted κ)).map (outlet κ) ∧
  (μ.restrict (converted κ)).map (outlet κ) = Kinetic.weight stock (Restart.Dilated.hazard κ rate) ∧
  (μ.restrict (converted κ)ᶜ).map (outlet κ) = liveSample κ w.plan.E u.aSystem 3 (κ*10) ∧
  ∀ t ∈ Duration κ,
    (clock κ (PulseEvents.count (w.observer.history w.run) 1)).total t =
      (liveSample κ w.plan.E u.aSystem 3 t).real univ +
        (Kinetic.weight stock (Restart.Dilated.hazard κ rate)).real {x | x.1 < t} ∧
    ∀ k ∈ Ioc (0:ℝ) 1, let A := region κ (w.plan.U k)
    μ.real (admitted κ t A) = (clock κ (PulseEvents.count (w.observer.history w.run) k)).total t ∧
    μ.real (admitted κ t A) = μ.real (living κ t ∩ inRegion κ A) +
      μ.real (leftBefore κ t ∩ inRegion κ A) ∧
    ∀ cost : ℝ, ∀ pc : 0 ≤ cost,
      ((history κ (PhotonCost.addDebit (w.observer.history w.run) cost pc)).volume k).fusion.total t =
        Fusion.fusionEnergy * μ.real (admitted κ t A)

theorem Sample.census (w : Sample d x y a α draw)
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    (ha : 0 < a) (q : w.Tagged u X U z H) : w.Census u H := by
  have p := pow_pos ha 2
  have := q.joined.finite
  have : IsFiniteMeasure (Restart.Dilated.law (a^2) H) := by
    unfold Restart.Dilated.law Restart.Dilated.population
    infer_instance
  have m (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) :
      MeasurableSet (region (a^2) (w.plan.U k)) :=
    (w.plan.labels.cuts.reg k (Ioc_subset_Icc_self hk)).op.measurableSet.preimage (back_meas _)
  refine ⟨tagged_occupation q p,tagged_outlet q p,outlet_density q p,
    Restart.Dilated.survival q p,?_⟩
  intro t ht
  refine ⟨?_,fun k hk => ⟨w.tagged_prefix ha q hk ht,census_at_origin q p (m k hk) t,
    fun cost pc => w.tagged_paid ha q cost pc hk ht⟩⟩
  have r := full_admission (m 1 Retain.full_cut) (w.admitted_full ha q) t
  exact (w.tagged_prefix ha q Retain.full_cut ht).symm.trans
    ((measureReal_congr r).trans (Restart.Dilated.inventory q p ht))

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

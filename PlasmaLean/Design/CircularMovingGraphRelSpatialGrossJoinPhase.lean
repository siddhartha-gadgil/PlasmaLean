/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinFixed

/-! # The other marginal is the measured phase law on spacetime -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

def fibre (L : Cloud) (z : Event) := (L z).map (Prod.mk z)

def phaseLaw (D : Set Space) (L : Cloud) :=
  (Clock.slab D 0 10).bind (fibre L)

theorem fibre_meas {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud}
    (k : Law ρ J L) : Measurable (fibre L) := by
  apply Measure.measurable_of_measurable_coe
  intro U m
  simp only [fibre,Measure.map_apply measurable_prodMk_left m]
  exact k.joint U m

theorem Complete.marked_law (q : Complete h a P) :
    Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) := by
  have b : ContDiff ℝ ∞ h := (funext q.resolution.partition.sum) ▸
    ContDiff.sum q.resolution.partition.smooth
  have n (x : Space) : 0 ≤ h x := by
    rw [← q.resolution.partition.sum x]
    exact Finset.sum_nonneg fun v hv => q.resolution.partition.nonneg v hv x
  exact weighted_law y i b n

theorem Complete.phase (q : Complete h a P) :
    (coupled a P).map phasePoint = phaseLaw D (cloud y i h) := by
  let := q.finite
  let := q.finite_population
  ext U m
  have j := m.preimage (phasePoint_meas (S:=S))
  have b : Measurable (fun p => kernel a p (Prod.mk p ⁻¹' (phasePoint ⁻¹' U))) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left j
  have l := living_measurable (first_meas (S:=S)) last_meas
  rw [Measure.map_apply phasePoint_meas m,coupled,Measure.compProd_apply j,
    Action.population,← lintegral_indicator l,Current.slab,
    lintegral_prod _ (b.indicator l).aemeasurable,phaseLaw,Measure.bind_apply m
      (fibre_meas q.marked_law).aemeasurable,Clock.slab]
  simp only [fibre,Measure.map_apply measurable_prodMk_left m]
  rw [lintegral_prod _ (q.marked_law.joint U m).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have c := q.fixed (t:=t) ⟨ht.1.le,ht.2⟩ (section_meas t m)
  have z : MeasurableSet (present (first (S:=S)) last t) :=
    (measurableSet_le first_meas measurable_const).inter
      (measurableSet_le measurable_const last_meas)
  rw [← lintegral_indicator z] at c
  exact c

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

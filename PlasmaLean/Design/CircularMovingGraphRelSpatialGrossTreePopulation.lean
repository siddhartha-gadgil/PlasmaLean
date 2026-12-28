/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeLoss

/-! # Matching the spacetime occupation of an arbitrary parent law -/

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

abbrev roots (μ : Measure Code) := Action.population μ beginAt endAt

def site (p : ℝ × Code) : Event := (p.1,path p.2 p.1)

theorem site_meas : Measurable site :=
  measurable_fst.prodMk eval_cont.measurable

theorem Basic.finite_roots (q : Basic D y i h μ) : IsFiniteMeasure (roots μ) := by
  let := q.finite
  let := finite_slab (μ:=μ)
  unfold roots Action.population
  infer_instance

theorem Basic.site (q : Basic D y i h μ) :
    (roots μ).map Tree.site = Clock.packet D ((y.u i).moment h) 0 10 := by
  let := q.finite
  ext A m
  have k := living_measurable (begin_meas (S:=token)) end_meas
  have p := m.preimage site_meas
  have z : Measurable (fun a : Event => ENNReal.ofReal ((y.u i).moment h a.1 a.2)) :=
    ((y.u i).parts q.regular).meas_mean.ennreal_ofReal
  rw [Measure.map_apply site_meas m,roots,Action.population,Measure.restrict_apply p,
    Current.slab,Measure.prod_apply (p.inter k),Clock.packet,
    withDensity_apply _ m,← lintegral_indicator m,Clock.slab,
    lintegral_prod _ (z.indicator m).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have b : MeasurableSet (Prod.mk t ⁻¹' A) := m.preimage measurable_prodMk_left
  have eq := q.active t ⟨ht.1.le,ht.2⟩ _ b
  rw [Clock.stock,withDensity_apply _ b,← lintegral_indicator b] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · congr 1
    ext u
    exact ⟨fun e => ⟨e.2.1,e.2.2,e.1⟩,fun e => ⟨e.2.2,e.1,e.2.1⟩⟩
  apply lintegral_congr
  intro x
  by_cases u : (t,x) ∈ A
  · rw [indicator_of_mem u,indicator_of_mem (show x ∈ Prod.mk t ⁻¹' A from u)]
  rw [indicator_of_notMem u,indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' A from u)]

theorem phase_site (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    (phaseLaw D (cloud y i h)).fst = Clock.packet D ((y.u i).moment h) 0 10 := by
  have w : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) := weighted_law y i m b
  ext A u
  rw [phaseLaw,Measure.fst_apply u,Measure.bind_apply (u.preimage measurable_fst)
    (fibre_meas w).aemeasurable,Clock.packet,withDensity_apply _ u,← lintegral_indicator u]
  apply lintegral_congr
  intro z
  rw [fibre,Measure.map_apply measurable_prodMk_left (u.preimage measurable_fst)]
  by_cases e : z ∈ A
  · have k : Prod.mk z ⁻¹' (Prod.fst ⁻¹' A) = (univ : Set Mark) := eq_univ_of_forall fun _ => e
    rw [k,indicator_of_mem e,w.real_mass]
  have k : Prod.mk z ⁻¹' (Prod.fst ⁻¹' A) = (∅ : Set Mark) :=
    eq_empty_of_forall_notMem fun _ => e
  rw [k,measure_empty,indicator_of_notMem e]

theorem Basic.phase_site (q : Basic D y i h μ) :
    (phaseLaw D (cloud y i h)).fst = (roots μ).map Tree.site :=
  (Tree.phase_site q.regular q.positive).trans q.site.symm

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

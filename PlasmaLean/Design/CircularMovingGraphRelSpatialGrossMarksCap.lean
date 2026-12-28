/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksLaw

/-! # Constructing marked measures on the momentum cap -/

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

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment


variable {R : ℝ} {f : PhaseMoment.Field ℝ}

/-- Lebesgue density in physical momentum on the cap of one species. -/
def capMass (R : ℝ) (f : PhaseMoment.Field ℝ) (z : ℝ × Space) :=
  (cap R).withDensity (fun p => ENNReal.ofReal (f z.1 z.2 p))

def tagged (i : Fin 4) (R : ℝ) (f : PhaseMoment.Field ℝ) : Cloud :=
  fun z => (capMass R f z).map (Prod.mk i)

theorem cap_finite (m : Major R f) (z : ℝ × Space) :
    IsFiniteMeasure (capMass R f z) :=
  isFiniteMeasure_withDensity_ofReal (m.slice z.1 z.2).2

theorem cap_test {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : Major R f) (n : ∀ t x, ∀ᵐ p ∂cap R, 0 ≤ f t x p)
    (z : ℝ × Space) (g : Space → G) :
    (∫ p, g p ∂capMass R f z) = ∫ p, f z.1 z.2 p • g p ∂cap R := by
  have k : Measurable (f z.1 z.2) := m.meas.comp (measurable_const.prodMk measurable_id)
  rw [capMass,integral_withDensity_eq_integral_toReal_smul k.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [n z.1 z.2] with p h
  rw [ENNReal.toReal_ofReal h]

theorem tagged_joint (m : Major R f) (i : Fin 4) {A : Set ((ℝ × Space) × Mark)}
    (a : MeasurableSet A) :
    Measurable (fun z => tagged i R f z (Prod.mk z ⁻¹' A)) := by
  let U := (fun p : (ℝ × Space) × Space => (p.1,i,p.2)) ⁻¹' A
  have k : MeasurableSet U :=
    a.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let g (p : (ℝ × Space) × Space) := ENNReal.ofReal (f p.1.1 p.1.2 p.2)
  have e (z : ℝ × Space) : tagged i R f z (Prod.mk z ⁻¹' A) =
      ∫⁻ p, U.indicator g (z,p) ∂cap R := by
    have b := a.preimage (measurable_prodMk_left (x:=z))
    rw [tagged,Measure.map_apply measurable_prodMk_left b,capMass,
      withDensity_apply _ (b.preimage measurable_prodMk_left),
      ← lintegral_indicator (b.preimage measurable_prodMk_left)]
    exact lintegral_congr fun p => indicator_comp_right (s:=U) (g:=g) (x:=p) (Prod.mk z)
  simp_rw [e]
  exact Measurable.lintegral_prod_right' (m.meas.ennreal_ofReal.indicator k)

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

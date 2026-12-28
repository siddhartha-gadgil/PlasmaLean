/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionRigidity

/-! # Almost every active instant on almost every individual history -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

theorem in_lifetime (h : SpatialLaw D ρ S μ B E X) {P : ℝ × Y → Prop}
    (m : MeasurableSet {p | P p}) (u : ∀ᵐ p ∂population μ B E, P p) :
    ∀ᵐ y ∂μ, ∀ᵐ t ∂volume.restrict (Icc (B y) (E y)), P (t,y) := by
  let := h.finite
  have f := living_measurable h.birth h.stop
  have q : MeasurableSet {p | p ∈ living B E → P p} := by
    convert f.compl.union m using 1
    ext p
    exact imp_iff_not_or
  rw [population,ae_restrict_iff' f,Current.slab,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at u
  have k : ∀ᵐ y ∂μ, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), (t,y) ∈ living B E → P (t,y) :=
    (Measure.ae_ae_comm q).mp (Measure.ae_ae_of_ae_prod u)
  filter_upwards [k] with y hy
  have a := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc (h.motion y).first.1 (h.motion y).last.2) hy
  filter_upwards [a,ae_restrict_mem measurableSet_Icc] with t l ht
  exact l ht

theorem Data.positive (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X) :
    ∀ᵐ p ∂population μ B E, 0 < ρ p.1 (X p.2 p.1) := by
  let := h.finite
  have f := living_measurable h.birth h.stop
  have g := measurableSet_lt (measurable_const (a:=(0:ℝ)))
    (e.density.comp (observedAt_meas h))
  rw [population,ae_restrict_iff' f,Current.slab]
  have q : MeasurableSet {p : ℝ × Y | p ∈ living B E → 0 < ρ p.1 (X p.2 p.1)} := by
    convert f.compl.union g using 1
    ext p
    exact imp_iff_not_or
  apply (Measure.ae_prod_iff_ae_ae q).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have v : t ∈ I := ⟨ht.1.le,ht.2⟩
  have l := measurableSet_lt (measurable_const (a:=(0:ℝ))) (e.law.density t v).1
  have u : ∀ᵐ x ∂stock D ρ t, 0 < ρ t x := by
    rw [ae_iff,stock,withDensity_apply _ (show MeasurableSet {x | ¬ 0 < ρ t x} from l.compl)]
    refine (lintegral_congr_ae (g:=fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem l.compl] with x hx
    exact ENNReal.ofReal_of_nonpos (le_of_not_gt hx)
  rw [← occupants h v] at u
  apply (ae_restrict_iff' (present_meas h t)).mp
  exact (ae_map_iff (slice_meas h t).aemeasurable l).mp u

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

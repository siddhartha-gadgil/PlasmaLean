/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionCalibrated

/-! # Integration over the active histories at a fixed time -/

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

def present (B E : Y → ℝ) (t : ℝ) := {y | t ∈ Icc (B y) (E y)}

theorem present_meas (h : SpatialLaw D ρ S μ B E X) (t : ℝ) :
    MeasurableSet (present B E t) :=
  (measurableSet_le h.birth measurable_const).inter (measurableSet_le measurable_const h.stop)

theorem slice_meas (h : SpatialLaw D ρ S μ B E X) (t : ℝ) :
    Measurable (fun y => X y t) := h.joint.comp (measurable_const.prodMk measurable_id)

theorem occupants (h : SpatialLaw D ρ S μ B E X) (ht : t ∈ I) :
    (μ.restrict (present B E t)).map (fun y => X y t) = stock D ρ t := by
  ext U m
  rw [Measure.map_apply (slice_meas h t) m,
    Measure.restrict_apply (m.preimage (slice_meas h t)),← h.active t ht U m]
  apply congrArg μ
  ext y
  exact and_comm.trans and_assoc

theorem Data.integrate_occupants (e : Data D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (ht : t ∈ I)
    {g : Space → ℝ} (m : Measurable g) :
    (∫ y in present B E t, g (X y t) ∂μ) = ∫ x in D, g x * ρ t x := by
  rw [← integral_map (slice_meas h t).aemeasurable m.aestronglyMeasurable,
    occupants h ht,stock,integral_withDensity_eq_integral_toReal_smul
      (e.law.density t ht).1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [e.causal ht] with x k
  rw [ENNReal.toReal_ofReal (causal_mass k),smul_eq_mul,mul_comm]

def progress (B E : Y → ℝ) (s t : ℝ) (y : Y) :=
  middle (B y) (E y) t - middle (B y) (E y) s

theorem segment (st : s ≤ t) :
    (∫ u in Ioc s t, (Icc a b).indicator (fun _ => (1:ℝ)) u) =
      middle a b t - middle a b s := by
  rw [integral_indicator measurableSet_Icc,Measure.restrict_congr_set
    (Ioc_ae_eq_Icc (μ:=volume) (a:=s) (b:=t)),Measure.restrict_restrict
      measurableSet_Icc,Icc_inter_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,mul_one]
  change max (min b t - max a s) 0 = _
  unfold middle
  rcases le_total t a with q|q
  · rw [max_eq_left q,max_eq_left (st.trans q),sub_self]
    exact max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans q))
  rw [max_eq_right q]
  rcases le_total (max a s) b with k|k
  · rw [min_eq_right k]
    exact max_eq_left (sub_nonneg.mpr (le_min k (max_le q st)))
  have u : b ≤ t := k.trans (max_le q st)
  rw [min_eq_left k,min_eq_left u,sub_self]
  exact max_eq_right (sub_nonpos.mpr k)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

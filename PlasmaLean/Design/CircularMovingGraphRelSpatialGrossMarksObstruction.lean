/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksSpread

/-! # A deterministic spatial drift cannot realize the microscopic velocity law -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- Strong microscopic matching would require the derivative of the
path itself to have the recorded position-velocity distribution. -/
def VelocitySlice (D : Set Space) (L : Cloud) (t : ℝ)
    (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space) :=
  ∀ U : Set (Space × Space), MeasurableSet U →
    μ {y | y ∈ present B E t ∧ (X y t,deriv (X y) t) ∈ U} =
      ∫⁻ x in D, L (t,x) {m | (x,transportVelocity m) ∈ U}

theorem Law.singular (k : Law ρ J L) (h : SpatialLaw D ρ S μ B E X) (ht : t ∈ I)
    {u : Space → Space} (m : Measurable u)
    (q : ∀ᵐ y ∂μ, y ∈ present B E t → deriv (X y) t = u (X y t))
    (r : VelocitySlice D L t μ B E X) :
    stock D ρ t univ = 0 := by
  let U := {xv : Space × Space | xv.2 = u xv.1}
  have a : MeasurableSet U := measurableSet_eq_fun measurable_snd (m.comp measurable_fst)
  have w : μ {y | y ∈ present B E t ∧ (X y t,deriv (X y) t) ∈ U} = 0 := by
    rw [r U a]
    exact (lintegral_congr (g:=fun _ => (0:ℝ≥0∞)) fun x => k.diffuse (t,x) (u x)).trans (by simp)
  rw [← occupants h ht,Measure.map_apply (slice_meas h t) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,← w]
  apply measure_congr
  filter_upwards [q] with y hy
  exact ⟨fun v => ⟨v,hy v⟩,fun v => v.1⟩

theorem Law.incompatible (k : Law ρ J L) (e : Gross.Action.Data D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (r : Matches D J μ X) (l : Sharp D ρ J μ X) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), 0 < stock D ρ t univ →
      ¬ VelocitySlice D L t μ B E X := by
  let := h.finite
  have u := e.rigid h r l
  rw [Action.population,ae_restrict_iff' (living_measurable h.birth h.stop),Current.slab] at u
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Measure.ae_ae_of_ae_prod u] with t ht q
  have m : Measurable (fun x => bulk ρ J (t,x)) :=
    e.bulk_meas.comp (measurable_const.prodMk measurable_id)
  exact fun p a => p.ne' (k.singular h ⟨ht.1.le,ht.2⟩ m q a)

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoGate

/-! # Nonpositive occupied drift controls every stopped readout -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

/-- Almost everywhere in occupied space is enough. No drift restriction
is imposed at births, at deaths, or off the dynamical population. -/
theorem damped (p : Process D y i P) (d : Regular D)
    (f : ∀ᵐ z ∂occupied D y i 0 10, g z ≤ 0) :
    ∀ᵐ z ∂P, (∀ t : ℝ, along g 0 t z ≤ 0) ∧ (∫ s in lived z, g (travel z s)) ≤ 0 := by
  have k := (p.occupation d).quasiMeasurePreserving.ae f
  rw [exposure, ae_restrict_iff' spanTime_meas] at k
  filter_upwards [Measure.ae_ae_of_ae_prod k, p.support] with z h hz
  have j := ae_restrict_of_ae_restrict_of_subset hz h
  have r : ∀ᵐ s ∂volume.restrict (lived z), g (travel z s) ≤ 0 := by
    filter_upwards [j, ae_restrict_mem (measurableSet_Ioc (a := (z first).1)
      (b := (z last).1))] with t m ht
    exact m (Ioc_subset_Icc_self ht)
  exact ⟨fun _ => integral_nonpos_of_ae
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right r), integral_nonpos_of_ae r⟩

theorem damped_charge (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (n : ∀ z ∈ chamber D y i 0 10, 0 ≤ u.1 z)
    (f : ∀ᵐ z ∂occupied D y i 0 10, u.2.1 z ≤ 0) :
    -(∫ z, u.2.1 z ∂occupied D y i 0 10) ≤ ∫ z, u.1 z ∂incoming D y i 0 10 := by
  let t : I := ⟨10, by norm_num [I]⟩
  obtain ⟨_, m, j⟩ := regularity d h
  rw [← p.mean d m j, ← integral_neg, ← p.corrected_mean d h t]
  apply integral_mono_of_nonneg _ ((p.equation _ h).1.integrable t)
  · filter_upwards [p.support, p.histories, (p.equation _ h).2] with z hz r a
    change -(∫ s in lived z, u.2.1 (travel z s)) ≤ realCorrected u t z
    rw [a.1, compensatedAt, along, inter_eq_self_of_subset_right hz]
    exact neg_le_sub_iff_le_add.mpr (by simpa using n _ (r.2.2.2.2.2.1 t.val t.property))
  · filter_upwards [p.damped d f] with z hz
    exact neg_nonneg.mpr hz.2

theorem damped_hits (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (n : ∀ z ∈ chamber D y i 0 10, 0 ≤ u.1 z)
    (f : ∀ᵐ z ∂occupied D y i 0 10, u.2.1 z ≤ 0)
    (w : ∀ z ∈ chamber D y i 0 10, z.2.1 ∈ U → 1 ≤ u.1 z) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ ∫ z, u.1 z ∂incoming D y i 0 10 := by
  have := p.finite
  let b : I := ⟨10, by norm_num [I]⟩
  rw [← p.corrected_mean d h b]
  refine le_trans ?_ (show (∫ z, realCorrected u b z + 0 ∂P) ≤ _ by simp)
  refine Stopping.contact (X := fun a z => u.1 (travel z a.val)) (p.equation _ h).1
    (integrable_const (0:ℝ)) (fun t => t.property.2) ?_ ?_ ?_ ?_ ?_
  · exact fun t => (regularity d h).1.measurable.comp (p.adapted t).measurable
  · filter_upwards [p.histories] with z r
    exact n _ (r.2.2.2.2.2.1 b.val b.property)
  · intro t
    filter_upwards [p.damped d f, (p.equation _ h).2] with z r a
    rw [add_zero, a.1, compensatedAt]
    linarith only [r.1 t.val]
  · filter_upwards [p.histories] with z r
    exact (regularity d h).1.comp (continuousOn_iff_continuous_domRestrict.mp r.1)
  · filter_upwards [p.histories] with z r
    rintro ⟨t,j,m⟩
    exact ⟨⟨t,j⟩,w _ (r.2.2.2.2.2.1 t j) m⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

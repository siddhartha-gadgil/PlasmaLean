/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPending

/-! # Separating the measured plasma from inactive time states -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {K L : Kernel State State}

/-- Absolute continuity in time prevents endpoint atoms in either source. -/
theorem weighted_open (d : Regular D) (y : SI.System W) (i : Fin 4) (h : State → ℝ)
    (r s : ℝ) : ∀ᵐ z ∂weight (box D y i r s) h, z.1 ∈ Ioo r s := by
  have := phase_finite d y i
  have e : ∀ᵐ x : ℝ ∂volume, x ≠ s := by
    rw [ae_iff]
    simp
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae e] with t j k
  exact ae_of_all _ fun _ => ⟨j.1,lt_of_le_of_ne j.2 k⟩

/-- Inactive particles have clocks strictly outside the proposed step. -/
theorem passive_outside (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    ∀ᵐ z ∂passive D y i r s, z.1 ∉ Icc r s := by
  refine ae_add_measure_iff.mpr ⟨?_,?_⟩
  · filter_upwards [weighted_open d y i _ s 10] with z h
    exact fun b => h.1.not_ge b.2
  filter_upwards [weighted_open d y i _ 0 r] with z h
  exact fun b => h.2.not_ge b.1

/-- Selecting the requested clock time recovers precisely the active
measured phase slice, without counting future births or past removals. -/
theorem snapshot_active (d : Regular D) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    (snapshot D y i t).restrict {z | z.1 = t} = sample D y i t := by
  have j : ∀ᵐ z ∂sample D y i t, z.1 = t := by
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_const)).mpr
    exact ae_of_all _ fun _ => rfl
  have k : ∀ᵐ z ∂passive D y i t t, z.1 ≠ t := by
    simpa using passive_outside d y i t t
  rw [snapshot,Measure.restrict_add,Measure.restrict_eq_self_of_ae_mem j,
    Measure.restrict_eq_zero.mpr (show passive D y i t t {z | z.1 = t} = 0 from
      by simpa using ae_iff.mp k),add_zero]

/-- Every augmented observation, including inactive stages, is supported
in one compact chamber across the pulse. -/
theorem snapshot_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (k : t ∈ I) :
    ∀ᵐ z ∂snapshot D y i t, z ∈ chamber D y i 0 10 := by
  refine ae_add_measure_iff.mpr ⟨sample_inside d y i k,ae_add_measure_iff.mpr ⟨?_,?_⟩⟩
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [box_inside d y i t 10] with z h
    exact ⟨⟨k.1.trans h.1.1,h.1.2⟩,h.2⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [box_inside d y i 0 t] with z h
  exact ⟨⟨h.1.1,h.1.2.trans k.2⟩,h.2⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

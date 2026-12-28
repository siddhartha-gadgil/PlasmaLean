/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingClockMoments
public import TauCeti.Probability.Moments.CompactDeterminacy

/-! # The complete conditional occupation clock is the mean elapsed interval -/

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

/-- A single null set suffices for every Borel time window. For a fixed
input the time marginal of the occupation kernel is the terminal-kernel
average of Lebesgue measure between the starting and stopping instants. -/
theorem Conditional.clock (p : Conditional D y i r s K L) :
    ∀ᵐ x ∂incoming D y i r s, (L x).map Prod.fst = elapsed r s x.1 (K x) := by
  have := p.endpoint
  have := p.occupation
  have e : ∀ᵐ x ∂incoming D y i r s, ∀ n : ℕ,
      (∫ t, t^n ∂(L x).map Prod.fst) = ∫ t, t^n ∂elapsed r s x.1 (K x) :=
    ae_all_iff.mpr p.moment
  filter_upwards [p.support,e] with x h m
  have j : ∀ᵐ t ∂(L x).map Prod.fst, t ∈ Icc r s :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
      (h.2.2.mono fun _ v => v.1.1)
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    (ae_iff.mp j) (ae_iff.mp (elapsed_inside r s x.1 (K x))) m

/-- A direct formula for the average elapsed time in any Borel set. -/
theorem elapsed_apply {μ : Measure State} (j : r ≤ t)
    (k : ∀ᵐ z ∂μ, z.1 ≤ s) {U : Set ℝ} (m : MeasurableSet U) :
    elapsed r s t μ U = ∫⁻ z, volume (U ∩ Ioc t z.1) ∂μ := by
  rw [elapsed,Measure.map_apply measurable_snd m,
    Measure.restrict_apply (measurable_snd m),
    Measure.prod_apply ((measurable_snd m).inter (lifespan_meas t))]
  apply lintegral_congr_ae
  filter_upwards [k] with z h
  have b : Prod.mk z ⁻¹' (Prod.snd ⁻¹' U ∩ lifespan t) = U ∩ Ioc t z.1 := rfl
  rw [b,Measure.restrict_apply (m.inter measurableSet_Ioc),
    inter_eq_self_of_subset_left (inter_subset_right.trans (Ioc_subset_Ioc j h))]

/-- The lifetime identity simultaneously for all Borel subsets of time. -/
theorem Conditional.time_windows (p : Conditional D y i r s K L) :
    ∀ᵐ x ∂incoming D y i r s, ∀ U : Set ℝ, MeasurableSet U →
      L x (Prod.fst ⁻¹' U) = ∫⁻ z, volume (U ∩ Ioc x.1 z.1) ∂K x := by
  filter_upwards [p.support,p.clock] with x h c
  intro U m
  rw [← Measure.map_apply measurable_fst m,c]
  exact elapsed_apply h.1.1.1 (h.2.1.mono fun _ v => v.1.1.2) m

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

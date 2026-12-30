/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSample

/-! # Left observations avoid the frontier almost everywhere in time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

def prior (n : ℕ) (t : ℝ) : ℝ := instant (preceding n t)

theorem prior_meas (n : ℕ) : Measurable (prior n) := by
  have m := ((measurable_id (α:=ℝ)).mul (measurable_const (a:=(n:ℝ)+1))).nat_ceil
  exact (measurable_of_countable (fun j : ℕ => instant (tick n (j-1)))).comp m

theorem prior_limit {t : ℝ} (h : t ∈ I) :
    Tendsto (fun n => prior n t) atTop (𝓝[I] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,Eventually.of_forall fun n =>
    (preceding n t).property⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => preceding_gap _ h)
    tendsto_one_div_add_atTop_nhds_zero_nat

def slab (z : Book) := Ioc (0:ℝ) 10 ∩ lived z

theorem clear (a : Cuts.Regular A) (p : Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict (slab z), particlePosition z t ∉ frontier A := by
  have := p.finite
  have u : ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict I, particlePosition z t ∉ frontier A := by
    apply (Measure.ae_ae_comm ?_).mpr
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t j
      exact avoid a p j
    exact isClosed_frontier.measurableSet.compl.preimage recovered_meas.snd.fst
  exact u.mono fun z h => ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left.trans Ioc_subset_Icc_self) h

theorem side_range (A : Set Space) (z : Book) (t : ℝ) :
    side A z t ∈ Icc (0:ℝ) 1 := by
  unfold side
  by_cases m : particlePosition z t ∈ A <;> simp [m]

theorem side_limit (a : Cuts.Regular A) (p : Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict (slab z),
      Tendsto (fun n => side A z (prior n t)) atTop (𝓝 (side A z t)) := by
  filter_upwards [p.histories,clear a p] with z h j
  have m : MeasurableSet (slab z) := measurableSet_Ioc.inter measurableSet_Ioc
  filter_upwards [j,ae_restrict_mem m] with t b l
  have r : t ∈ I := Ioc_subset_Icc_self l.1
  have c : ContinuousWithinAt (particlePosition z) I t := h.1.snd.fst t r
  have g := c.tendsto.comp (prior_limit r)
  have u : ∀ᶠ n in atTop, side A z (prior n t) = side A z t := by
    by_cases q : particlePosition z t ∈ closure A
    · have k : particlePosition z t ∈ interior A := by_contra fun w => b ⟨q,w⟩
      filter_upwards [g.eventually (isOpen_interior.eventually_mem k)] with n v
      change particlePosition z (prior n t) ∈ interior A at v
      rw [side,side,indicator_of_mem (interior_subset k),indicator_of_mem (interior_subset v)]
    filter_upwards [g.eventually (isClosed_closure.isOpen_compl.eventually_mem q)] with n v
    change particlePosition z (prior n t) ∉ closure A at v
    rw [side,side,indicator_of_notMem (fun y => q (subset_closure y)),
      indicator_of_notMem (fun y => v (subset_closure y))]
  exact tendsto_const_nhds.congr' (u.mono fun _ e => e.symm)

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

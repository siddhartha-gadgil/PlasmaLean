/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalDecay

/-! # Closed path tests in the completed history law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

/-- A hit can include tangency. No transverse crossing or positive
residence time is needed for measurability. -/
theorem hit_meas {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : Book → ℝ → Z) (q : ∀ t, Measurable (fun z => f z t))
    (c : ∀ᵐ z ∂Q, ContinuousOn (f z) I) {A : Set Z} (h : IsClosed A) :
    NullMeasurableSet {z | ∃ t ∈ I, f z t ∈ A} Q := by
  rcases A.eq_empty_or_nonempty with rfl | u
  · simp
  have : Nonempty I := ⟨⟨0, by norm_num [I]⟩⟩
  let d := denseSeq I
  let m : Set Book := ⋂ r : ℚ, ⋂ _ : 0 < r, ⋃ j : ℕ,
    {z | infDist (f z (d j)) A < (r : ℝ)}
  have p : MeasurableSet m :=
    MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun j => measurableSet_lt
        ((continuous_infDist_pt A).measurable.comp (q _)) measurable_const
  refine p.nullMeasurableSet.congr ?_
  filter_upwards [c] with z hz
  simp only [m, mem_iInter, mem_iUnion, mem_ofPred_eq]
  have l := (continuous_infDist_pt A).comp_continuousOn hz
  have v : Continuous (fun t : I => infDist (f z t) A) :=
    continuousOn_iff_continuous_domRestrict.mp l
  constructor
  · intro w
    obtain ⟨s, hs, e⟩ := (show IsCompact I from isCompact_Icc).exists_isMinOn
      ⟨0, by norm_num [I]⟩ l
    refine ⟨s, hs, (h.mem_iff_infDist_zero u).2 (le_antisymm ?_ infDist_nonneg)⟩
    by_contra! g
    obtain ⟨r, b, a⟩ := exists_rat_btwn g
    obtain ⟨j, j'⟩ := w r (by exact_mod_cast b)
    exact (lt_irrefl _) (j'.trans_le (a.le.trans (e (d j).property)))
  rintro ⟨s, hs, e⟩ r b
  exact (denseRange_denseSeq I).exists_mem_open
    (isOpen_lt v (continuous_const (y := (r : ℝ))))
    ⟨⟨s, hs⟩, show infDist (f z s) A < (r : ℝ) by
      rw [infDist_zero_of_mem e]
      exact_mod_cast b⟩

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

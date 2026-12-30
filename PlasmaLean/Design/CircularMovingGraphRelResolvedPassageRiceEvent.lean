/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceActive

/-! # A completed-measurable visitor event on a closed set -/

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

variable {u : Jet Phase} {σ : ℝ}

variable {U : Set Space} {ℓ : ℝ}

def samplesHit (A : Set Space) :=
  {z : Book | ∀ n : ℕ, ∃ s : Stamp, infDist (particlePosition z (instant s)) A < 1 / (n+1:ℝ)}

theorem samples_meas (A : Set Space) : MeasurableSet (samplesHit A) := by
  unfold samplesHit
  simp only [ofPred_forall,ofPred_exists]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro s
  exact measurableSet_lt ((continuous_infDist_pt A).measurable.comp
    (recovered_meas.comp measurable_prodMk_right).snd.fst) measurable_const

theorem samples_iff (c : IsClosed A) (n : A.Nonempty)
    (c₁ : ContinuousOn (particlePosition z) I) :
    z ∈ samplesHit A ↔ z ∈ hit A := by
  let f t := infDist (particlePosition z t) A
  have h : ContinuousOn f I := (continuous_infDist_pt A).comp_continuousOn c₁
  constructor
  · intro j
    obtain ⟨t,r,b⟩ := isCompact_Icc.exists_isMinOn
      (show I.Nonempty from ⟨0,by norm_num [I]⟩) h
    refine ⟨t,r,(c.mem_iff_infDist_zero n).mpr (le_antisymm ?_ infDist_nonneg)⟩
    apply ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards with i
    obtain ⟨s,q⟩ := j i
    exact (show f t ≤ f (instant s) from b s.property).trans q.le
  rintro ⟨t,k,w⟩ m
  have e : f t = 0 := (c.mem_iff_infDist_zero n).mp w
  have a := (h t k).tendsto.comp (prior_limit k)
  rw [e] at a
  obtain ⟨j,p⟩ := (a.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 1 / (m+1:ℝ)))).exists
  exact ⟨preceding j t,p⟩

theorem hit_nullMeasurable (p : Process D y i P) (h : IsClosed A) :
    NullMeasurableSet (hit A) P := by
  rcases A.eq_empty_or_nonempty with rfl|n
  · simp [hit]
  apply (samples_meas A).nullMeasurableSet.congr
  filter_upwards [p.histories] with z k
  exact samples_iff h n k.1.snd.fst

theorem visitors_meas (p : Process D y i P) (h : IsClosed U) (l : 0 < ℓ) :
    NullMeasurableSet (reaching U ℓ) P :=
  (hit_nullMeasurable p ((Homeomorph.smulOfNeZero ℓ l.ne' :
    Space ≃ₜ Space).isClosedMap U h)).congr (reached p l U).symm

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

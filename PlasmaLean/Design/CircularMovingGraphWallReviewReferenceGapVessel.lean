/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapGeometry

/-! # Reference gap on every sufficiently small positive parallel vessel offset -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

variable {i o : CurvedFace} {l a b μ p q r : ℝ} {U V D : Set Space}

theorem measured_collar (o : CurvedFace) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Ioo (0:ℝ) δ,
      volume.real (cthickening a (range (chart o))) < ε := by
  have cp : IsCompact (range (chart o)) := o.emb.periodicTorus.isCompact_range_torusMap
  have t := tendsto_measure_cthickening (μ := volume) (s := range (chart o))
    ⟨1,one_pos,cp.cthickening.measure_lt_top.ne⟩
  rw [cp.isClosed.closure_eq,show volume (range (chart o)) = 0 from o.torus_null] at t
  have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at v
  obtain ⟨δ,hd,s⟩ := Metric.mem_nhds_iff.mp (v.eventually (gt_mem_nhds p))
  refine ⟨δ,hd,fun a ha => s ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha.1]
  exact ha.2

theorem secondgap (h : ReferenceStack i o l μ p q U V D)
    (pl : 0 < l) (pa : 0 < a) (pb : 0 < b) (first : First i l a (middle i o))
    (pr : 0 < r) (off : ∀ x ∈ cthickening r (range (chart o)), 0 < x 0^2 + x 1^2) :
    ∃ a₀ ∈ Ioo (0:ℝ) r, ∀ s ∈ Ioo (0:ℝ) a₀, ∀ (f g : Label) (P Q R : Space → Space),
      Square f → Square g →
      Flux (chart i) (chart o) (l • i.X) (l • i.Y) (l • o.Y) (body i) (body o)
        (vessel o s) f g P Q R →
      4 * (a * weightedRow i f f + b * weightedRow o g g) ≤
        WallL2.magnetic (body i) (body o) (vessel o s) P Q R := by
  have cp : IsCompact (range (chart o)) := o.emb.periodicTorus.isCompact_range_torusMap
  have c : Collar o (cthickening r (range (chart o))) := ⟨cp.cthickening,
    self_subset_cthickening _,off⟩
  obtain ⟨ε,pe,apply_gap⟩ := small_gap (nested h) c pl pa pb first
  obtain ⟨δ,pd,thin⟩ := measured_collar o pe
  refine ⟨min δ (r/2),⟨lt_min pd (half_pos pr),(min_le_right _ _).trans_lt (half_lt_self pr)⟩,?_⟩
  intro s hs f g P Q R sf sg data
  have m : MeasurableSet (gap o s) := isOpen_thickening.measurableSet.diff
    isClosed_closure.measurableSet
  have inc := near_sheet h.oo hs.1
  have sub := (closure_mono inc).trans ((closure_thickening_subset_cthickening _ _).trans
    (cthickening_mono ((hs.2.le.trans (min_le_right _ _)).trans (half_le_self pr.le)) _))
  have e := (measureReal_mono (μ := volume) (inc.trans (thickening_subset_cthickening _ _))
    cp.cthickening.measure_lt_top.ne).trans_lt (thin s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩)
  apply apply_gap (gap o s) m sub e f g P Q R sf sg ⟨data.core,data.first⟩
    ⟨data.shell,?_⟩ ⟨data.exterior,data.last⟩
  rw [h.same]
  exact data.middle

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

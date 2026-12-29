/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRadialDuration

/-! # A common open region around both marked tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space} {K : Set Space} {x : Space}

structure Window (D : Set Space) : Prop where
  op : IsOpen D
  compact : IsCompact (closure D)
  cover : closure D ⊆ core w.v.R w.v.z
  first : range (torusMap w.pair.R w.pair.z) ⊆ D
  second : range (torusMap w.pair.S w.pair.w) ⊆ D
  filled : closure (core w.pair.S w.pair.w) ⊆ D

theorem window : ∃ D, Window w D := by
  let K := (range (torusMap w.pair.R w.pair.z) ∪ range (torusMap w.pair.S w.pair.w)) ∪
    closure (core w.pair.S w.pair.w)
  have c : IsCompact K :=
    (w.pair.one.emb.periodicTorus.isCompact_range_torusMap.union
      w.pair.two.emb.periodicTorus.isCompact_range_torusMap).union
     (w.v.dom.ci.of_isClosed_subset isClosed_closure (w.pair.inside.trans subset_closure))
  have s : K ⊆ core w.v.R w.v.z :=
    union_subset (union_subset w.pair.first w.pair.second) w.pair.inside
  obtain ⟨r,p,f⟩ := c.exists_cthickening_subset_open w.v.dom.oi s
  have b := self_subset_thickening p K
  have j : closure (thickening r K) ⊆ cthickening r K :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  exact ⟨_,isOpen_thickening,c.cthickening.of_isClosed_subset isClosed_closure j,j.trans f,
    (subset_union_left.trans subset_union_left).trans b,
    (subset_union_right.trans subset_union_left).trans b,subset_union_right.trans b⟩

variable {w} {D : Set Space}

theorem Window.positive (h : Window w D) : 0 < volume.real D :=
  ENNReal.toReal_pos (h.op.measure_pos volume ((range_nonempty _).mono h.first)).ne'
    ((measure_mono subset_closure).trans_lt h.compact.measure_lt_top).ne

include pl in
theorem Window.volume_eq (h : Window w D) :
    volume.real (Dilation.back L ⁻¹' D) = L^3 * volume.real D :=
  volume_scale pl h.op.measurableSet

include pl in
theorem Window.volume_positive (h : Window w D) :
    0 < volume.real (Dilation.back L ⁻¹' D) := by
  rw [h.volume_eq pl]
  exact mul_pos (pow_pos pl 3) h.positive

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

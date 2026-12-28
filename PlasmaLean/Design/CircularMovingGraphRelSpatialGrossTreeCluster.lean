/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCompact

/-! # Compactness for laws prepared to increasing depths -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

theorem in_bounded (r : Basic D y i h (Q : Measure Code)) :
    Q ∈ bounded D (Splice.starts D y i h univ).toNNReal := by
  have b : (Q : Measure Code) univ = Splice.starts D y i h univ := by
    rw [← r.starts,Measure.map_apply left_meas MeasurableSet.univ,preimage_univ]
  refine ⟨?_,(Q.null_iff_toMeasure_null _).mpr ?_⟩
  · rw [← b]
    exact le_rfl
  exact ae_iff.mp (r.paths.mono fun _ e => Splice.causal_iff.mpr e)

structure Sequence (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (N : ℕ → FiniteMeasure Code) (L : Filter ℕ) (Q : FiniteMeasure Code) :
    Prop where
  prepared : ∀ n, Prepared a D y i 0 n h (N n : Measure Code)
  grows : L ≤ atTop
  limit : Tendsto N L (𝓝 Q)
  causal : ∀ᵐ u ∂(Q : Measure Code), Trajectory D (beginAt u) (endAt u) (path u)

theorem cluster (a : Schedule) (l : Enclosed D y i)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ N L Q, L.NeBot ∧ Sequence a D y i h N L Q := by
  choose ν r using fun n => prepare a l 0 n m b
  let N (n : ℕ) : FiniteMeasure Code := ⟨ν n,(r n).finite⟩
  let e := Ultrafilter.of (atTop : Filter ℕ)
  let C := (Splice.starts D y i h univ).toNNReal
  obtain ⟨_,_,w⟩ := l.data m b
  have u : ∀ n, N n ∈ bounded D C := fun n => in_bounded (r n).toBasic
  have z : (e.map N : Filter (FiniteMeasure Code)) ≤ 𝓟 (bounded D C) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (univ_mem' u))
  obtain ⟨Q,k,j⟩ := (bounded_compact w.region.reg C).ultrafilter_le_nhds (e.map N) z
  refine ⟨N,e,Q,inferInstance,r,Ultrafilter.of_le _,j,?_⟩
  have t : ∀ᵐ u ∂(Q : Measure Code), Splice.causal D u :=
    ae_iff.mpr ((Q.null_iff_toMeasure_null _).mp k.2)
  exact t.mono fun _ z => Splice.causal_iff.mp z

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

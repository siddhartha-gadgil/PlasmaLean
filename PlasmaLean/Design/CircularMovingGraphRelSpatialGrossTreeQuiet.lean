/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTransferCount

/-! # No persistent oscillation at any prescribed interior time -/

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
variable {B : Measure ℝ} {T : Set ℝ} {r s : ℝ}

theorem packed_one (w : Ioo r s ⊆ T) (p : Disturbed δ (Ioo r s) u) :
    Packed δ T 1 u := by
  refine ⟨{(r,s)},⟨?_,?_,?_⟩,rfl⟩
  · intro f e
    rw [Finset.mem_singleton.mp e]
    exact w
  · simp
  · intro f e
    rw [Finset.mem_singleton.mp e]
    exact p

theorem CountBound.quiet [IsFiniteMeasure B] (p : CountBound δ μ B) (z : B {t} = 0) :
    ∀ᵐ u ∂μ, ∃ r > 0, ¬Disturbed δ (Ioo (t-r) (t+r)) u := by
  rw [ae_iff]
  let E := {u | ¬ ∃ r > 0, ¬Disturbed δ (Ioo (t-r) (t+r)) u}
  change μ E = 0
  by_contra h
  obtain ⟨T,l,m,w⟩ := exists_isOpen_lt_of_lt {t} (μ E) (z.trans_lt (pos_iff_ne_zero.mpr h))
  obtain ⟨r,k,b⟩ := Metric.isOpen_iff.mp m t (l (mem_singleton t))
  rw [Real.ball_eq_Ioo] at b
  have f := p.tail m.measurableSet 1
  rw [Nat.cast_one,one_mul] at f
  apply w.not_ge
  apply le_trans _ f
  apply measure_mono
  intro u j
  exact packed_one b (of_not_not fun v => j ⟨r,k,v⟩)

variable [L.NeBot]

theorem TrackedLimit.few (p : TrackedLimit a D y i h N L Q) (l : Enclosed D y i) :
    ∀ᵐ u ∂(Q : Measure Code), ∀ k, ∃ n, ¬Packed (a.radius k) univ n u := by
  apply ae_all_iff.mpr
  intro k
  have := timing_finite a l (p.prepared 0).regular (p.prepared 0).positive k 0
  exact (p.count k).bounded

theorem TrackedLimit.quiet (p : TrackedLimit a D y i h N L Q) (l : Enclosed D y i)
    (j : t ∈ Ioo (0 : ℝ) 10) :
    ∀ᵐ u ∂(Q : Measure Code), ∀ k, ∃ r > 0,
      ¬Disturbed (a.radius k) (Ioo (t-r) (t+r)) u := by
  apply ae_all_iff.mpr
  intro k
  have := timing_finite a l (p.prepared 0).regular (p.prepared 0).positive k 0
  exact (p.count k).quiet (timing_singleton a D y i h k 0 j)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

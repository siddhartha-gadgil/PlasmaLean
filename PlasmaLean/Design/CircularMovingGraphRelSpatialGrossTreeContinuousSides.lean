/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeOneSided

/-! # Càdlàg held momentum and continuity away from path-dependent jumps -/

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
variable {R : Measure (Tree.Path D)}
variable {u₀ : Tree.Path D}

theorem OnCap.right_cont (p : OnCap y i u₀) : IsRightContinuous (carried i u₀) := by
  intro t
  rw [ContinuousWithinAt]
  by_cases b : t < birth u₀
  · rw [show carried i u₀ t = departing i u₀ (birth u₀) by rw [carried,ite_eq_left b] ]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT b] with r l
    rw [carried,ite_eq_left l.2]
  by_cases e : t < death u₀
  · rw [carried_live i ⟨le_of_not_gt b,e⟩]
    apply (p.right t).congr'
    filter_upwards [Ioo_mem_nhdsGT e] with r l
    exact (carried_live i ⟨(le_of_not_gt b).trans l.1.le,l.2⟩).symm
  rw [carried_end i p.strict (le_of_not_gt e)]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r l
  exact (carried_end i p.strict ((le_of_not_gt e).trans (le_of_lt l))).symm

theorem OnCap.left_limit (p : OnCap y i u₀) (t : ℝ) :
    Tendsto (carried i u₀) (𝓝[<] t) (𝓝 (before i u₀ t)) := by
  by_cases b : t ≤ birth u₀
  · rw [before,ite_eq_left b]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r l
    rw [carried,ite_eq_left ((show r < t from l).trans_le b)]
  by_cases e : t ≤ death u₀
  · rw [before_live i ⟨lt_of_not_ge b,e⟩]
    apply (p.left t).congr'
    filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge b)] with r l
    exact (carried_live i ⟨l.1.le,l.2.trans_le e⟩).symm
  rw [before,ite_eq_right b,ite_eq_right e]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge e)] with r l
  exact (carried_end i p.strict l.1.le).symm

theorem OnCap.cadlag (p : OnCap y i u₀) : IsCadlag (carried i u₀) :=
  ⟨p.right_cont,fun t => ⟨_,p.left_limit t⟩⟩

theorem OnCap.continuous (p : OnCap y i u₀)
    (f : t ∉ Ioo (birth u₀) (death u₀) ∨ SmoothAt (walk u₀) t) :
    ContinuousAt (carried i u₀) t := by
  have e : before i u₀ t = carried i u₀ t := by
    rcases lt_trichotomy t (birth u₀) with a|rfl|a
    · rw [before,ite_eq_left a.le,carried,ite_eq_left a]
    · rw [before,ite_eq_left le_rfl,carried_live i ⟨le_rfl,p.strict⟩]
    rcases lt_trichotomy t (death u₀) with d|rfl|d
    · rw [before_live i ⟨a,d.le⟩,carried_live i ⟨a.le,d⟩,arriving,departing,
        (f.resolve_left (not_not.mpr ⟨a,d⟩)).2.1]
    · rw [before_live i ⟨p.strict,le_rfl⟩,carried_end i p.strict le_rfl]
    rw [before,ite_eq_right a.not_ge,ite_eq_right d.not_ge,carried_end i p.strict d.le]
  rw [continuousAt_iff_punctured_nhds,← nhdsLT_sup_nhdsGT]
  exact tendsto_sup.mpr ⟨by rw [← e]; exact p.left_limit t,(p.right_cont t).tendsto⟩


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

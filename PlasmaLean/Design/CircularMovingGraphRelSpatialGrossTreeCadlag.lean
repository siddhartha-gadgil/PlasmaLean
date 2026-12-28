/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeSideLimits

/-! # Càdlàg velocity and absence of fixed interior jumps -/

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

structure RegularVelocity (X : ℝ → Space) : Prop where
  right : ∀ t, Tendsto (_root_.slope X t) (𝓝[>] t) (𝓝 (outgoing X t))
  left : ∀ t, Tendsto (_root_.slope X t) (𝓝[<] t) (𝓝 (incoming X t))
  cadlag : IsCadlag (outgoing X)
  limit : ∀ t, Tendsto (outgoing X) (𝓝[<] t) (𝓝 (incoming X t))

def SmoothAt (X : ℝ → Space) (t : ℝ) : Prop :=
  HasDerivAt X (outgoing X t) t ∧ incoming X t = outgoing X t ∧ ContinuousAt (outgoing X) t

theorem Schedule.fine (a : Schedule) {ε : ℝ} (e : 0 < ε) : ∃ k, 2*a.radius k ≤ ε := by
  obtain ⟨k,l⟩ := (a.shrinks.eventually (gt_mem_nhds (half_pos e))).exists
  exact ⟨k,by linarith⟩

theorem few_steady (p : ∀ k, ∃ n, ¬Packed (a.radius k) univ n u) (t : ℝ) :
    Steady (path u) t (𝓝[<] t) ∧ Steady (path u) t (𝓝[>] t) := by
  constructor
  · apply steady_of_quiet (path u).continuous
      (Eventually.mono self_mem_nhdsWithin fun _ g => LT.lt.ne' g)
    intro ε e
    obtain ⟨k,l⟩ := a.fine e
    obtain ⟨b,w,j⟩ := (quiet_both (p k) t).1
    exact ⟨b,t,a.radius k,w,⟨w.le,le_rfl⟩,Ioo_mem_nhdsLT w,l,j⟩
  apply steady_of_quiet (path u).continuous
    (Eventually.mono self_mem_nhdsWithin fun _ g => LT.lt.ne g)
  intro ε e
  obtain ⟨k,l⟩ := a.fine e
  obtain ⟨b,w,j⟩ := (quiet_both (p k) t).2
  exact ⟨t,b,a.radius k,w,⟨le_rfl,w.le⟩,Ioo_mem_nhdsGT w,l,j⟩

theorem few_regular (p : ∀ k, ∃ n, ¬Packed (a.radius k) univ n u) :
    RegularVelocity (path u) := by
  have g := fun t => (few_steady p t).2
  have f := fun t => (few_steady p t).1
  have j := fun t => (f t).moving g (f t).into
  exact ⟨fun t => (g t).out,fun t => (f t).into,
    ⟨fun t => (g t).moving g (g t).out,fun t => ⟨_,j t⟩⟩,j⟩

theorem quiet_regular (p : ∀ k, ∃ n, ¬Packed (a.radius k) univ n u)
    (q : ∀ k, ∃ r > 0, ¬Disturbed (a.radius k) (Ioo (t-r) (t+r)) u) :
    SmoothAt (path u) t := by
  have k : Steady (path u) t (𝓝[≠] t) := by
    apply steady_of_quiet (path u).continuous
      (Eventually.mono self_mem_nhdsWithin fun _ j => Ne.symm j)
    intro ε e
    obtain ⟨n,l⟩ := a.fine e
    obtain ⟨r,b,m⟩ := q n
    have f : t ∈ Ioo (t-r) (t+r) := ⟨sub_lt_self _ b,lt_add_of_pos_right _ b⟩
    exact ⟨t-r,t+r,a.radius n,f.1.trans f.2,Ioo_subset_Icc_self f,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds f),l,fun g => m (Or.inr (Or.inr g))⟩
  obtain ⟨v,w⟩ := k.converges
  have b := sample_out (w.mono_left (nhdsGT_le_nhdsNE t))
  have d := sample_in (w.mono_left (nhdsLT_le_nhdsNE t))
  rw [← b] at w d
  exact ⟨hasDerivAt_iff_tendsto_slope.mpr w,d,
    continuousAt_iff_punctured_nhds.mpr (k.moving (fun r => (few_steady p r).2) w)⟩

variable [L.NeBot]

theorem TrackedLimit.regular (p : TrackedLimit a D y i h N L Q) (l : Enclosed D y i) :
    ∀ᵐ u ∂(Q : Measure Code), RegularVelocity (path u) :=
  (p.few l).mono fun _ e => few_regular e

theorem TrackedLimit.smooth (p : TrackedLimit a D y i h N L Q) (l : Enclosed D y i)
    (j : t ∈ Ioo (0 : ℝ) 10) :
    ∀ᵐ u ∂(Q : Measure Code), SmoothAt (path u) t := by
  filter_upwards [p.few l,p.quiet l j] with u f q
  exact quiet_regular f q


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

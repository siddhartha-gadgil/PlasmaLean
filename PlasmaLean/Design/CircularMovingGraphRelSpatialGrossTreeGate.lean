/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCarriedPhase

/-! # Local constancy of the live indicator at prescribed times -/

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

theorem endpoint_off {T : ℝ} {f : Tree.Path D → ℝ} {g : Tree.Path D → Space}
    {ρ S : ℝ → Space → ℝ} (m : Measurable f) (k : Measurable g)
    (e : R.map (fun u => (f u,g u)) = live D ρ T + packet D S 0 10) (p : t ≠ T) :
    ∀ᵐ u ∂R, f u ≠ t := by
  have b := measurableSet_singleton t
  have j := congrArg (fun μ : Measure Event => μ ({t} ×ˢ univ)) e
  rw [Measure.map_apply (m.prodMk k) (b.prod MeasurableSet.univ),add_apply,
    off_live _ _ b MeasurableSet.univ p.symm,packet_slice,zero_add] at j
  simpa only [ae_iff,not_not,preimage,mem_prod,mem_singleton_iff,mem_univ,and_true] using j

theorem Microscopic.begins (p : Microscopic D y i h R) (k : t ≠ 0) :
    ∀ᵐ u ∂R, birth u ≠ t :=
  endpoint_off p.paths.birth (p.paths.joint.comp (p.paths.birth.prodMk measurable_id))
    p.paths.starts k

theorem Microscopic.finishes (p : Microscopic D y i h R) (k : t ≠ 10) :
    ∀ᵐ u ∂R, death u ≠ t :=
  endpoint_off p.paths.stop (p.paths.joint.comp (p.paths.stop.prodMk measurable_id))
    p.paths.ends k

theorem Microscopic.gate (p : Microscopic D y i h R) (t : ℝ) :
    ∀ᵐ u ∂R, ∀ᶠ s in 𝓝[I] t, u ∈ present birth death s ↔ u ∈ present birth death t := by
  have b : ∀ᵐ u ∂R, t = 0 ∨ birth u ≠ t := by
    by_cases z : t = 0
    · exact ae_of_all _ fun _ => Or.inl z
    exact (p.begins z).mono fun _ k => Or.inr k
  have e : ∀ᵐ u ∂R, t = 10 ∨ death u ≠ t := by
    by_cases z : t = 10
    · exact ae_of_all _ fun _ => Or.inl z
    exact (p.finishes z).mono fun _ k => Or.inr k
  filter_upwards [b,e] with u l r
  have j : ∀ᶠ s in 𝓝[I] t, birth u ≤ s ↔ birth u ≤ t := by
    rcases lt_trichotomy (birth u) t with k|k|k
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds k)] with s f
      exact iff_of_true (le_of_lt f) k.le
    · have w := l.resolve_right (not_not.mpr k)
      filter_upwards [self_mem_nhdsWithin] with s f
      exact iff_of_true (k.le.trans (w.le.trans f.1)) k.le
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds k)] with s f
    exact iff_of_false (not_le_of_gt f) k.not_ge
  have m : ∀ᶠ s in 𝓝[I] t, s ≤ death u ↔ t ≤ death u := by
    rcases lt_trichotomy t (death u) with k|k|k
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds k)] with s f
      exact iff_of_true (le_of_lt f) k.le
    · have w := r.resolve_right (not_not.mpr k.symm)
      filter_upwards [self_mem_nhdsWithin] with s f
      exact iff_of_true (f.2.trans (w.ge.trans k.le)) k.le
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds k)] with s f
    exact iff_of_false (not_le_of_gt f) k.not_ge
  filter_upwards [j,m] with s x y
  exact and_congr x y


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

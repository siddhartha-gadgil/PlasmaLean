/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeChord

/-! # One-sided derivative limits and right velocity -/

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
variable {a b r s z : ℝ} {U T : Set ℝ} {X : ℝ → Space}
variable {L : Filter ℝ} [L.NeBot]

/-- Countably sampled chords give jointly measurable versions also
on the exceptional set where the one-sided derivative does not exist. -/
def outgoing (X : ℝ → Space) (t : ℝ) :=
  limUnder atTop fun n => _root_.slope X t (t + stepSize n)

def incoming (X : ℝ → Space) (t : ℝ) :=
  limUnder atTop fun n => _root_.slope X t (t - stepSize n)

theorem sample_out (q : Tendsto (_root_.slope X t) (𝓝[>] t) (𝓝 v)) :
    outgoing X t = v := by
  have j : Tendsto (fun n => t + stepSize n) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using stepSize_limit.const_add t,
      Eventually.of_forall fun n => lt_add_of_pos_right t (stepSize_pos n)⟩
  exact (q.comp j).limUnder_eq

theorem sample_in (q : Tendsto (_root_.slope X t) (𝓝[<] t) (𝓝 v)) :
    incoming X t = v := by
  have j : Tendsto (fun n => t - stepSize n) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using stepSize_limit.const_sub t,
      Eventually.of_forall fun n => sub_lt_self t (stepSize_pos n)⟩
  exact (q.comp j).limUnder_eq

theorem Steady.converges (p : Steady X t L) :
    ∃ v, Tendsto (_root_.slope X t) L (𝓝 v) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε e
  obtain ⟨v,k⟩ := p (ε/3) (by positivity)
  refine ⟨closedBall v (ε/3),mem_map.mpr (k.mono fun _ h => h.1),?_⟩
  intro x l y m
  rw [mem_closedBall] at l m
  exact (dist_triangle_right x y v).trans_lt (by linarith)

theorem Steady.out (p : Steady X t (𝓝[>] t)) :
    Tendsto (_root_.slope X t) (𝓝[>] t) (𝓝 (outgoing X t)) := by
  obtain ⟨w,k⟩ := p.converges
  rwa [sample_out k]

theorem Steady.into (p : Steady X t (𝓝[<] t)) :
    Tendsto (_root_.slope X t) (𝓝[<] t) (𝓝 (incoming X t)) := by
  obtain ⟨w,k⟩ := p.converges
  rwa [sample_in k]

theorem Steady.moving (p : Steady X t L)
    (g : ∀ t, Steady X t (𝓝[>] t)) (h : Tendsto (_root_.slope X t) L (𝓝 v)) :
    Tendsto (outgoing X) L (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨w,k⟩ := p (ε/3) (by positivity)
  have j : dist v w ≤ ε/3 :=
    le_of_tendsto (h.dist tendsto_const_nhds) (k.mono fun _ b => b.1)
  filter_upwards [k] with r m
  have z : dist (outgoing X r) w ≤ ε/3 :=
    le_of_tendsto ((g r).out.dist tendsto_const_nhds) m.2
  exact (dist_triangle_right _ _ w).trans_lt (by linarith)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

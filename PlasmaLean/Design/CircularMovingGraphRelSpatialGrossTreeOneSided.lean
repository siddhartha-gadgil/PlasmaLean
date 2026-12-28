/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCarried

/-! # Momentum limits and one-sided kinematics on every lifetime -/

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

structure OnCap (y : SI.System W) (i : Fin 4) (u : Tree.Path D) : Prop where
  strict : birth u < death u
  velocity : RegularVelocity (walk u)
  support : ∀ t, outgoing (walk u) t ∈ speedSet y i ∧ incoming (walk u) t ∈ speedSet y i

theorem RegularPaths.onCap (p : RegularPaths D y i h R) : ∀ᵐ u ∂R, OnCap y i u := by
  filter_upwards [p.lifetimes,p.regular,p.speeds] with _ k m b
  exact ⟨k,m,b⟩

theorem OnCap.right (p : OnCap y i u₀) (t : ℝ) :
    Tendsto (departing i u₀) (𝓝[>] t) (𝓝 (departing i u₀ t)) :=
  ((invert_continuous y i _ (p.support t).1).tendsto).comp
    (tendsto_nhdsWithin_iff.mpr ⟨(p.velocity.cadlag.isRightContinuous t).tendsto,
      Eventually.of_forall fun x => (p.support x).1⟩)

theorem OnCap.left (p : OnCap y i u₀) (t : ℝ) :
    Tendsto (departing i u₀) (𝓝[<] t) (𝓝 (arriving i u₀ t)) :=
  ((invert_continuous y i _ (p.support t).2).tendsto).comp
    (tendsto_nhdsWithin_iff.mpr ⟨p.velocity.limit t,Eventually.of_forall fun x => (p.support x).1⟩)

theorem carried_live (i : Fin 4) (e : t ∈ Ico (birth u₀) (death u₀)) :
    carried i u₀ t = departing i u₀ t := by
  rw [carried,ite_eq_right e.1.not_gt,ite_eq_left e.2]

theorem carried_end (i : Fin 4) (e : birth u₀ < death u₀) (k : death u₀ ≤ t) :
    carried i u₀ t = arriving i u₀ (death u₀) := by
  rw [carried,ite_eq_right (e.trans_le k).not_gt,ite_eq_right k.not_gt]

theorem before_live (i : Fin 4) (e : t ∈ Ioc (birth u₀) (death u₀)) :
    before i u₀ t = arriving i u₀ t := by
  rw [before,ite_eq_right e.1.not_ge,ite_eq_left e.2]

theorem OnCap.after (p : OnCap y i u₀) (e : t ∈ Ico (birth u₀) (death u₀)) :
    Tendsto (_root_.slope (walk u₀) t) (𝓝[>] t) (𝓝 (SI.speed i (carried i u₀ t))) := by
  rw [carried_live i e,departing,speed_invert (p.support t).1]
  exact p.velocity.right t

theorem OnCap.prior (p : OnCap y i u₀) (e : t ∈ Ioc (birth u₀) (death u₀)) :
    Tendsto (_root_.slope (walk u₀) t) (𝓝[<] t) (𝓝 (SI.speed i (before i u₀ t))) := by
  rw [before_live i e,arriving,speed_invert (p.support t).2]
  exact p.velocity.left t

theorem OnCap.cap (p : OnCap y i u₀) (t : ℝ) :
    carried i u₀ t ∈ closedBall 0 (y.u i).R := by
  rw [carried]
  split_ifs
  · exact invert_mem (p.support _).1
  · exact invert_mem (p.support _).1
  exact invert_mem (p.support _).2


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

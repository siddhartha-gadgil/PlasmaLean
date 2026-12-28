/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeInherit

/-! # Finite hierarchies with estimates independent of deeper refinements -/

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

structure Schedule where
  radius : ℕ → ℝ
  positive : ∀ j, 0 < radius j
  shrinks : Tendsto radius atTop (𝓝 0)
  centers : ℕ → Finset Space
  covers : ∀ j, Cover (centers j) (radius j)

theorem schedules : Nonempty Schedule := by
  choose T k using fun j => exists_cover (stepSize_pos j)
  exact ⟨stepSize,stepSize_pos,stepSize_limit,T,k⟩

def child (a : Schedule) (i : Fin 4) (j : ℕ) (h : Space → ℝ) :=
  Windows.weight (a.positive j) i (a.centers j) h

/-- Sum of all endpoint budgets down to a fixed level, independent of
the depth at which the terminal laws are chosen. -/
def budget (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    ℕ → ℕ → (Space → ℝ) → ℝ
  | 0, j, h => allowance D y i (a.centers j) (child a i j h)
      (fun v => mass D y i (child a i j h v))
  | k+1, j, h => allowance D y i (a.centers j) (child a i j h)
      (fun v => budget a D y i k (j+1) (child a i j h v))

structure Prepared (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4)
    (j n : ℕ) (h : Space → ℝ) (μ : Measure Code) : Prop extends Basic D y i h μ where
  estimates : ∀ k < n, Response D y i h μ (a.radius (j+k)) (budget a D y i k j h)

theorem prepare (a : Schedule) (l : Enclosed D y i) (j n : ℕ)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ μ, Prepared a D y i j n h μ := by
  induction n generalizing j h with
  | zero =>
    obtain ⟨μ,e⟩ := leaf l m b
    exact ⟨μ,e,fun _ k => False.elim (Nat.not_lt_zero _ k)⟩
  | succ n ih =>
    have z : Windows.Resolution i (a.radius j) (a.centers j) h (child a i j h) :=
      (a.covers j).resolve (a.positive j) i m b
    choose M r using fun v : a.centers j =>
      ih (j+1) (z.smooth v v.property) (z.nonneg v v.property)
    have q : Family D y i (a.radius j) h (child a i j h) M :=
      ⟨z,fun v => (r v).toBasic⟩
    obtain ⟨P,w⟩ := q.assemble
    refine ⟨P.map flatten,q.merge w,?_⟩
    rintro (_|k) p
    · rw [budget,Nat.add_zero]
      exact q.immediate w (a.positive j)
    rw [budget,show j+(k+1)=j+1+k by omega]
    exact q.inherit w (fun v => (r v).estimates k (Nat.lt_of_succ_lt_succ p))

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

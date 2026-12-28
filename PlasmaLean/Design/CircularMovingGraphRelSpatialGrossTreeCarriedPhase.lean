/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeContinuousSides

/-! # Carried phase law at almost every time on the whole pulse -/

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

theorem RegularPaths.no_jump (p : RegularPaths D y i h R) (t : ℝ) :
    ∀ᵐ u ∂R, ContinuousAt (carried i u) t := by
  by_cases d : t ∈ Ioo (0 : ℝ) 10
  · filter_upwards [p.onCap,p.fixed t d] with _ k j
    exact k.continuous (Or.inr j)
  filter_upwards [p.onCap] with u k
  apply k.continuous
  left
  exact fun j => d ⟨u.motion.first.1.trans_lt j.1,j.2.trans_le u.motion.last.2⟩

theorem carried_eq (i : Fin 4) (l : t ∈ Icc (birth u₀) (death u₀))
    (j : HasDerivAt (walk u₀) v t) : carried i u₀ t = momentum i u₀ t := by
  rw [carried,ite_eq_right l.1.not_gt,momentum,j.deriv]
  rcases l.2.eq_or_lt with rfl|w
  · rw [ite_eq_right (lt_irrefl _),arriving,
      sample_in (j.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))]
  rw [ite_eq_left w,departing,sample_out (j.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))]

def jointPoint (i : Fin 4) (t : ℝ) (u : Tree.Path D) : Space × Mark :=
  (walk u t,i,carried i u t)

theorem jointPoint_meas (D : Set Space) (i : Fin 4) (t : ℝ) :
    Measurable (jointPoint (D:=D) i t) :=
  ((walk_meas D).comp measurable_prodMk_left).prodMk (measurable_const.prodMk
    ((carried_meas D i).comp measurable_prodMk_left))

def Slice (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ)
    (R : Measure (Tree.Path D)) (t : ℝ) :=
  ∀ U : Set (Space × Mark), MeasurableSet U →
    R {u | u ∈ present birth death t ∧ jointPoint i t u ∈ U} =
      ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U)

theorem RegularPaths.carried_slices (p : RegularPaths D y i h R) :
    ∀ᵐ t ∂period, Slice D y i h R t := by
  filter_upwards [p.slices] with t k
  intro U m
  rw [← k.2.1 U m]
  apply measure_congr
  filter_upwards [k.1] with u j
  apply and_congr_right
  intro b
  rw [jointPoint,carried_eq i b (j b)]
  rfl


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

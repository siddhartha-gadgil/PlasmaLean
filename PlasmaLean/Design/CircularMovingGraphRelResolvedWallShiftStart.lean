/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftLaw

/-! # Starting restrictions for a discounted thermal barrier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {V : ℝ × Space → ℝ} {b : ℝ} {G : Set Book}

theorem discounted_start (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (n : ∀ z, 0 ≤ V z) (l : 0 ≤ b)
    (a : ∀ z ∈ chamber D y i 0 10, V (z.1, z.2.1) ≤ u.1 z ∧ u.1 z ≤ 3 * V (z.1, z.2.1))
    (f : ∀ᵐ z ∂occupied D y i 0 10, u.2.1 z ≤ -(b * V (z.1, z.2.1)))
    (g : ∀ t : I, MeasurableSet[available t] G)
    (r : ∀ᵐ z ∂P.restrict G, V ((z first).1, (z first).2.1) ≤ C)
    (w : ∀ z ∈ chamber D y i 0 10, z.2.1 ∈ U → 1 ≤ V (z.1, z.2.1)) :
    (P.restrict G).real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ P.real G * (3 * C) := by
  have m : ∀ z ∈ chamber D y i 0 10, 0 ≤ u.1 z :=
    fun z hz => (n _).trans (a z hz).1
  have k := f.mono fun _ e => e.trans (neg_nonpos.mpr (mul_nonneg l (n _)))
  refine p.start_hits d h m k (fun z hz q => (w z hz q).trans (a z hz).1) g ?_
  filter_upwards [r,ae_restrict_of_ae p.histories] with z s j
  have e : travel z 0 = z first := by simpa only [instant_first] using j.2.1 first
  have o := j.2.2.2.2.2.1 0 (by norm_num [I])
  rw [e] at o
  exact (a _ o).2.trans (mul_le_mul_of_nonneg_left s (by norm_num))

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

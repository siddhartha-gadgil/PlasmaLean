/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMark

/-! # Consistent occupation measures between every two grid times -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}

/-- Adjacent windows add as measures on history times phase state. -/
theorem between_add (H : Measure (ℕ → State)) (L : ℕ → Kernel State State)
    {a : ℕ} (j : n ≤ a) (k : a ≤ m) :
    between H L n a + between H L a m = between H L n m :=
  Finset.sum_Ico_consecutive _ j k

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Any schedule carrying a certified bridge is ordered. -/
theorem monotone : Monotone τ := monotone_nat_of_le_succ fun n => (p.step n).ordered

/-- On every coarser interval the exact phase occupation is recovered. -/
theorem between_second (h : n ≤ m) :
    (between H L n m).map Prod.snd = occupied D y i (τ n) (τ m) := by
  induction m, h using Nat.le_induction with
  | base => simp [between,occupied,weight,box]
  | succ m h u =>
    rw [between_succ H L h,Measure.map_add _ _ measurable_snd,u,p.mark_second]
    exact (weight_cut (p.step n).regular y i (plasma y i) (p.monotone h)
      (p.step m).ordered).symm

/-- No coarse window charges one trajectory with occupation longer than
the elapsed scheduled time. -/
theorem between_first (h : n ≤ m) :
    (between H L n m).map Prod.fst ≤ ENNReal.ofReal (τ m - τ n) • H := by
  induction m, h using Nat.le_induction with
  | base => simp [between]
  | succ m h u =>
    rw [between_succ H L h,Measure.map_add _ _ measurable_fst]
    apply (add_le_add u (p.mark_first _)).trans
    rw [← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr (p.monotone h))
      (sub_nonneg.mpr (p.step m).ordered),show τ m - τ n + (τ (m+1) - τ m) =
        τ (m+1) - τ n by ring]

/-- Every joint occupation law is finite. -/
theorem between_finite (h : n ≤ m) : IsFiniteMeasure (between H L n m) := by
  apply (Measure.isFiniteMeasure_map_iff measurable_snd.aemeasurable).mp
  rw [p.between_second h]
  exact occupied_finite (p.step n).regular y i _ _

/-- Integrability of the actual generator is inherited on every window. -/
theorem between_integrable (g : u ∈ tests y i) (h : n ≤ m) :
    Integrable (fun z => u.2.1 z.2) (between H L n m) := by
  induction m, h using Nat.le_induction with
  | base => simp [between]
  | succ m h j =>
    have k := ((p.step m).tests_reg _ g).2.2
    rw [← p.mark_second m] at k
    rw [between_succ H L h]
    exact j.add_measure (k.comp_measurable measurable_snd)

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

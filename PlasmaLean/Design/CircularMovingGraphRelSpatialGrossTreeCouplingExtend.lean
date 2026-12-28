/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCore

/-! # Extending conditional kernels across births and removals -/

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
variable {K L : Kernel State State}

/-- Apply the first kernel on the chosen time window, the second elsewhere. -/
def onWindow (r s : ℝ) (K H : Kernel State State) : Kernel State State := by
  classical
  exact Kernel.piecewise (s:=Prod.fst ⁻¹' (Icc r s)) (measurable_fst measurableSet_Icc) K H

/-- Gluing transition kernels preserves the probability normalization. -/
instance onWindow_markov (r s : ℝ) (K H : Kernel State State)
    [IsMarkovKernel K] [IsMarkovKernel H] : IsMarkovKernel (onWindow r s K H) := by
  unfold onWindow
  infer_instance

/-- Occupation kernels remain finite under the same extension. -/
instance onWindow_finite (r s : ℝ) (K H : Kernel State State)
    [IsFiniteKernel K] [IsFiniteKernel H] : IsFiniteKernel (onWindow r s K H) := by
  unfold onWindow
  infer_instance

/-- The original transition applies at every active input. -/
theorem onWindow_in (K H : Kernel State State) {x : State} (h : x.1 ∈ Icc r s) :
    onWindow r s K H x = K x := by
  classical
  rw [onWindow,Kernel.piecewise_apply]
  exact ite_eq_left h

/-- No active transition is used on a frozen input. -/
theorem onWindow_out (K H : Kernel State State) {x : State} (h : x.1 ∉ Icc r s) :
    onWindow r s K H x = H x := by
  classical
  rw [onWindow,Kernel.piecewise_apply]
  exact ite_eq_right h

/-- Splitting the input measure identifies the extended output law. -/
theorem onWindow_comp (d : Regular D) (y : SI.System W) (i : Fin 4)
    (k : s ∈ I) (l : r ≤ s) (K H : Kernel State State) :
    onWindow r s K H ∘ₘ snapshot D y i r =
      K ∘ₘ incoming D y i r s + H ∘ₘ passive D y i r s := by
  rw [snapshot_start d y i k l,Measure.comp_add]
  exact congrArg₂ (· + ·)
    (Measure.comp_congr ((incoming_inside d y i l).mono fun _ h => onWindow_in _ _ h.1))
    (Measure.comp_congr ((passive_outside d y i r s).mono fun _ h => onWindow_out _ _ h))

/-- Nonparticipating states pass through unchanged and accumulate no
occupation. The two measured marginals are preserved exactly. -/
theorem Conditional.extended (p : Conditional D y i r s K L) (j : r ∈ I) (k : s ∈ I) :
    onWindow r s K Kernel.id ∘ₘ snapshot D y i r = snapshot D y i s ∧
    onWindow r s L 0 ∘ₘ snapshot D y i r = occupied D y i r s := by
  have h : (0 : Kernel State State) ∘ₘ passive D y i r s = 0 := by
    ext U m
    rw [Measure.bind_apply m (Kernel.aemeasurable _)]
    simp
  rw [onWindow_comp p.regular y i k p.ordered,onWindow_comp p.regular y i k p.ordered,
    p.marginals.1,p.marginals.2,Measure.id_comp,h,add_zero,snapshot_end p.regular y i j p.ordered]
  exact ⟨rfl,rfl⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

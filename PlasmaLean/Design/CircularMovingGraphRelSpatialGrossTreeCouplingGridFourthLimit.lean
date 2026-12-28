/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFourthBound

/-! # Decay of the maximal-error cost under geometric mesh refinement -/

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
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- At each mark, the cost of monitoring the interval containing the
mark, anchored at the beginning of that interval. -/
def fourthCost (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (n : ℕ) (z : Marked) := ‖fourthRate y i u (predicted n z) z.2‖
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The monitoring costs are measurable on the marked history space. -/
theorem cost_meas (j : u ∈ tests y i) (n : ℕ) :
    Measurable (fourthCost y i u n) := by
  have m := p.regularity j
  have h := fourth_meas y i m.1 m.2.1 (p.regularity ((closed y i).mul _ j _ j)).2.1
  exact (h.comp ((predicted_meas n).prodMk measurable_snd)).norm

/-- One integrable majorant controls all mesh costs. -/
theorem cost_major (j : u ∈ tests y i) :
    ∃ f : Marked → ℝ, Integrable f Q ∧
      ∀ᵐ z ∂Q, ∀ n, ‖fourthCost y i u n z‖ ≤ f z := by
  obtain ⟨C,h⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  have k := p.drift_int ((closed y i).mul _ j _ j)
  have v := ((k.norm.const_mul 6).add ((p.drift_int j).norm.const_mul
    (8*C + 4*C))).const_mul ((C+C)^2)
  refine ⟨_,v,?_⟩
  filter_upwards [p.marked_support] with z r
  intro n
  rw [fourthCost,norm_norm]
  exact fourth_bound y i (h _ (r.1 _ (mem_univ _))) (h _ r.2)

/-- Summing maximal costs over the mesh has vanishing limit. The
angular coefficient may be singular since only integrability against
the measured law enters the dominated convergence argument. -/
theorem cost_limit (j : u ∈ tests y i) :
    Tendsto (fun n : ℕ => ∫ z, fourthCost y i u (2^n) z ∂Q) atTop (𝓝 0) := by
  obtain ⟨f,h,k⟩ := p.cost_major j
  rw [← integral_zero Marked ℝ]
  refine tendsto_integral_of_dominated_convergence f
    (fun _ => (p.cost_meas j _).aestronglyMeasurable) h
    (fun n => k.mono fun _ e => e (2^n)) ?_
  filter_upwards [p.state_recovery] with z e
  have c : Continuous (fun x => ‖fourthRate y i u x z.2‖) := by
    have := (p.regularity j).1
    unfold fourthRate
    fun_prop
  have m := (c.tendsto _).comp e
  simpa only [Function.comp_def,fourthCost,fourthRate,sub_self,zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul,add_zero,norm_zero] using m

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

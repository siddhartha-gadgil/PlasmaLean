/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSum

/-! # Strong convergence of every observed scalar test at occupation marks -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The squared prediction error is integrable under the measured
occupation, uniformly bounded on its compact phase support. -/
theorem error_int (j : u ∈ tests y i) (n : ℕ) :
    Integrable (fun z => (u.1 z.2 - u.1 (predicted n z))^2) Q := by
  have := p.marked
  have m := (p.regularity j).1.measurable
  obtain ⟨C,k⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  refine Integrable.of_bound
    (((m.comp measurable_snd).sub (m.comp (predicted_meas n))).pow_const (2:ℕ)).aestronglyMeasurable
    ((C+C)^2) ?_
  filter_upwards [p.marked_support] with z h
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (k _ h.2) (k _ (h.1 _ (mem_univ _))))) _

/-- One fixed error constant works at every mesh size. -/
theorem error_bound (j : u ∈ tests y i) :
    ∃ C : ℝ, ∀ n : ℕ, (∫ z, (u.1 z.2 - u.1 (predicted n z))^2 ∂Q) ≤ 1 / (n+1:ℝ) * C := by
  obtain ⟨q,m,_,h⟩ := p.square_estimate j
  refine ⟨∫ z, q z ∂Q,fun n => mesh_bound (n:=n) (p.error_int j n) m p.time ?_⟩
  intro k r
  have e := (h _ _ (tick_step r).1).2
  rw [(tick_step r).2] at e
  refine le_trans (le_of_eq (integral_congr_ae ?_)) e
  filter_upwards [ae_restrict_mem (measurable_during _ _)] with z v
  rw [predicted_eq r z v]

/-- Every scalar jet has vanishing mean-square error when its marked
phase is predicted solely from the history and the occupation time. -/
theorem error_limit (j : u ∈ tests y i) :
    Tendsto (fun n => ∫ z, (u.1 z.2 - u.1 (predicted n z))^2 ∂Q) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := p.error_bound j
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const C
  rw [zero_mul] at t
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) h t

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

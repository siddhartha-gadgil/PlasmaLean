/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathMesh

/-! # Loss of all residual variation for zero-bracket kinetic observables -/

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
variable {g : State → ℝ} {z : Book} {v w : I}

/-- A signed occupation cost retaining the exact linear drift in the
centered second moment. -/
def defect (u : Transition.Jet State) (n : ℕ) (z : Marked) :=
  2 * (u.1 z.2 - u.1 (predicted n z)) * u.2.1 z.2 +
    discrepancy u n z * ‖u.2.1 z.2‖

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem defect_meas (j : u ∈ tests y i) (n : ℕ) : Measurable (defect u n) := by
  have h := (p.regularity j).1.measurable
  have k : Measurable (fun z : Marked => u.2.1 z.2) := (p.regularity j).2.1.comp measurable_snd
  exact ((measurable_const.mul ((h.comp measurable_snd).sub
    (h.comp (predicted_meas n)))).mul k).add ((p.discrepancy_meas j n).mul k.norm)

theorem defect_major (j : u ∈ tests y i) :
    ∃ f : Marked → ℝ, Integrable f Q ∧
      ∀ᵐ z ∂Q, ∀ n, ‖defect u n z‖ ≤ f z := by
  obtain ⟨C,h⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  refine ⟨_,(p.drift_int j).norm.const_mul (2*(C+C)+2),?_⟩
  filter_upwards [p.marked_support] with z r
  intro n
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (h _ r.2) (h _ (r.1 _ (mem_univ _))))) (by norm_num)
  exact mul_le_mul_of_nonneg_right (remainder_bound _ _ _ _) (norm_nonneg _)

theorem defect_int (j : u ∈ tests y i) (n : ℕ) : Integrable (defect u n) Q := by
  obtain ⟨_,e,h⟩ := p.defect_major j
  exact e.mono' (p.defect_meas j n).aestronglyMeasurable (h.mono fun _ f => f n)

/-- Dominated convergence for the signed costs on the occupation law.
No uniform bound on the measured force or on its density is used. -/
theorem defect_limit (j : u ∈ tests y i) :
    Tendsto (fun n : ℕ => ∫ z, defect u (2^n) z ∂Q) atTop (𝓝 0) := by
  obtain ⟨f,h,k⟩ := p.defect_major j
  rw [← integral_zero Marked ℝ]
  refine tendsto_integral_of_dominated_convergence f
    (fun _ => (p.defect_meas j _).aestronglyMeasurable) h
    (fun n => k.mono fun _ e => e (2^n)) ?_
  filter_upwards [p.state_recovery,p.discrepancy_limit j] with z e l
  have q := (((((p.regularity j).1.tendsto _).comp e).const_sub (u.1 z.2)).const_mul 2).mul_const
    (u.2.1 z.2)
  simpa only [defect,Function.comp_def,sub_self,mul_zero,zero_mul,add_zero] using
    q.add (l.mul_const ‖u.2.1 z.2‖)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

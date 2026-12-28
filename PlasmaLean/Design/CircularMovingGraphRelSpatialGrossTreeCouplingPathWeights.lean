/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathPenalty

/-! # Adapted predictableSlope term and bounded nonlinear remainder for the compensated path -/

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

def change (u : Transition.Jet State) (a : Stamp) (z : Book) :=
  corrected u a z - corrected u first z

def predictableSlope (u : Transition.Jet State) (a : Stamp) (z : Book) :=
  slope (change u a z) (change u a z)

def remainder (u : Transition.Jet State) (a b : Stamp) (z : Book) :=
  ‖predictableSlope u a z - slope (change u a z + (u.1 (z b) - u.1 (z a))) (change u b z)‖

theorem remainder_bound (u : Transition.Jet State) (a b : Stamp) (z : Book) :
    ‖remainder u a b z‖ ≤ 2 := by
  rw [remainder,norm_norm]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (slope_le _ _) (slope_le _ _)).trans (by norm_num)

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem change_known (j : u ∈ tests y i) (a : Stamp) :
    StronglyMeasurable[observed a] (change u a) :=
  (p.corrected_adapted j a).sub
    ((p.corrected_adapted j first).mono (observed.mono (first_le a)))

theorem change_meas (j : u ∈ tests y i) (a : Stamp) : Measurable (change u a) :=
  ((p.change_known j a).mono (observed.le a)).measurable

theorem linear_known (j : u ∈ tests y i) (a : Stamp) :
    StronglyMeasurable[observed a] (predictableSlope u a) :=
  slope_cont.comp_stronglyMeasurable ((p.change_known j a).prodMk (p.change_known j a))

theorem remainder_meas (j : u ∈ tests y i) (a b : Stamp) :
    Measurable (remainder u a b) :=
  (((p.linear_known j a).mono (observed.le a)).measurable.sub
    (slope_cont.measurable.comp (((p.change_meas j a).add
      (((p.regularity j).1.measurable.comp (measurable_pi_apply b)).sub
        ((p.regularity j).1.measurable.comp (measurable_pi_apply a)))).prodMk
          (p.change_meas j b)))).norm

theorem penalty_int (j : u ∈ tests y i) (a : Stamp) :
    Integrable (fun z => penalty (change u a z)) P := by
  have := p.finite
  exact Integrable.of_bound (penalty_cont.measurable.comp (p.change_meas j a)).aestronglyMeasurable
    1 (ae_of_all _ fun _ => penalty_le _)

/-- Cancellation of the predictable linear term uses only first moments. -/
theorem linear_cancel (j : u ∈ tests y i) (h : a ≤ b) :
    Integrable (fun z => predictableSlope u a z * (change u b z - change u a z)) P ∧
      (∫ z, predictableSlope u a z * (change u b z - change u a z) ∂P) = 0 := by
  have := p.finite
  have m := p.linear_known j a
  have e (v : Stamp) : Integrable (predictableSlope u a * corrected u v) P :=
    (p.corrected_int j v).bdd_mul (m.mono (observed.le a)).aestronglyMeasurable
      (ae_of_all _ fun _ => slope_le _ _)
  have q : (fun z => predictableSlope u a z * (change u b z - change u a z)) =
      predictableSlope u a * corrected u b - predictableSlope u a * corrected u a := by
    ext z
    simp only [Pi.sub_apply,Pi.mul_apply,change]
    ring
  rw [q]
  refine ⟨(e b).sub (e a),?_⟩
  rw [integral_sub' (e b) (e a),sub_eq_zero,
    ← integral_condExp (observed.le a) (f := predictableSlope u a * corrected u b)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left m (e b) (p.corrected_int j b),
    (p.martingale j).2 h] with z k l
  rw [k,Pi.mul_apply,l]
  rfl

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

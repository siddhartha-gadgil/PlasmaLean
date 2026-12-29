/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftInverse

/-! # The partial inverse maps the rotating noise to the tangent projection -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

/-- Tangential orthogonal projector on the scattering part of phase
space. The zero-frequency branch carries no angular noise. -/
def tangentPart (κ : ℝ) (q : Space) (l k : Fin 3) :=
  if 0 < κ ∧ q ≠ 0 then (if l = k then 1 else 0) - q l * q k / ‖q‖^2 else 0

theorem tangent_symm (κ : ℝ) (q : Space) (l k : Fin 3) :
    tangentPart κ q l k = tangentPart κ q k l := by
  simp only [tangentPart,eq_comm (a:=l) (b:=k),mul_comm (q l)]

theorem axis_flip (l j : Fin 3) (q : Space) :
    axisVelocity l q j = -axisVelocity j q l := by
  fin_cases l <;> fin_cases j <;> simp [axisVelocity]

theorem inverse_scale (a : 0 < κ) (h : q ≠ 0) :
    Real.sqrt (2 * (κ / ‖q‖^3)) * ‖q‖^2 = Real.sqrt (2*κ) * Real.sqrt ‖q‖ := by
  have d := norm_pos_iff.mpr h
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

theorem tangent_inverse (b : 0 ≤ κ)
    (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3) (x : State) (l k : Fin 3) :
    ∑ j, inverseColumn κ l j x.2.2 * sigma y i j k x = tangentPart κ x.2.2 l k := by
  rcases b.eq_or_lt with e|a
  · subst κ
    simp [inverseColumn,tangentPart]
  by_cases h : x.2.2 = 0
  · simp [inverseColumn,tangentPart,h]
  have m := norm_pos_iff.mpr h
  have r : 0 < Real.sqrt (2 * (κ / ‖x.2.2‖^3)) := by positivity
  have l₀ (j : Fin 3) : inverseColumn κ l j x.2.2 * sigma y i j k x =
      (axisVelocity j x.2.2 l * axisVelocity j x.2.2 k) / ‖x.2.2‖^2 := by
    rw [inverseColumn,sigma,frequency,d,← inverse_scale a h,
      axis_flip l j,axis_flip k j]
    field_simp
  simp only [l₀,← Finset.sum_div,axis_tensor,tangentPart,ite_eq_left (show 0 < κ ∧ x.2.2 ≠ 0 from ⟨a,h⟩),sub_div]
  split <;> simp [m.ne']

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

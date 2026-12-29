/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftGeometry

/-! # Factorization of the angular noise through its active projector -/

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

theorem sigma_tangent (y : SI.System W) (i : Fin 4) (j : Fin 3) (x : State) :
    ∑ l, x.2.2 l * sigma y i j l x = 0 := by
  have h (l : Fin 3) : sigma y i j l x = -sigma y i l j x := by
    rw [sigma,sigma,axis_flip l j,mul_neg]
  calc
    _ = - ∑ l, x.2.2 l * sigma y i l j x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [h l,mul_neg]
    _ = 0 := by rw [sigma_radial,neg_zero]

theorem tangent_sigma (a : 0 ≤ κ) (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (x : State) (j k : Fin 3) :
    ∑ l, tangentPart κ x.2.2 j l * sigma y i k l x = sigma y i k j x := by
  rcases a.eq_or_lt with e|e
  · subst κ
    simp [sigma,frequency,d]
  by_cases h : x.2.2 = 0
  · simp only [sigma,frequency,d]
    simp [h]
  rw [tangent_apply ⟨e,h⟩,sigma_tangent,mul_zero,sub_zero]

theorem complement_sigma (a : 0 ≤ κ) (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (x : State) (j k : Fin 3) :
    ∑ l, angularComplement κ x.2.2 j l * sigma y i k l x = 0 := by
  simp [angularComplement,sub_mul,Finset.sum_sub_distrib,tangent_sigma a d]

theorem complete_covariance (κ : ℝ) (q : Space) (j k : Fin 3) :
    (∑ l, tangentPart κ q j l * tangentPart κ q k l) +
      (∑ l, angularComplement κ q j l * angularComplement κ q k l) =
      if j = k then 1 else 0 := by
  rw [tangent_product,complement_product,angularComplement]
  ring

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftProjector

/-! # Projection identities for the angular and independent noise directions -/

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

theorem tangent_apply (a : 0 < κ ∧ q ≠ 0) (f : Fin 3 → ℝ) (j : Fin 3) :
    ∑ l, tangentPart κ q j l * f l =
      f j - (q j / ‖q‖ ^ 2) * ∑ l, q l * f l := by
  simp only [tangentPart,ite_eq_left a,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · simp
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tangent_radial (κ : ℝ) (q : Space) (j : Fin 3) :
    ∑ l, q l * tangentPart κ q j l = 0 := by
  by_cases a : 0 < κ ∧ q ≠ 0
  · have e : ∑ l, q l * q l = ‖q‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [sq]
    simp only [mul_comm _ (tangentPart κ q j _)]
    rw [tangent_apply a,e,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr a.2)),sub_self]
  simp [tangentPart,a]

theorem tangent_product (κ : ℝ) (q : Space) (j k : Fin 3) :
    ∑ l, tangentPart κ q j l * tangentPart κ q k l = tangentPart κ q j k := by
  by_cases a : 0 < κ ∧ q ≠ 0
  · rw [tangent_apply a,tangent_radial,mul_zero,sub_zero,tangent_symm]
  simp [tangentPart,a]

def angularComplement (κ : ℝ) (q : Space) (j k : Fin 3) :=
  (if j = k then 1 else 0) - tangentPart κ q j k

theorem orthogonal_parts (κ : ℝ) (q : Space) (j k : Fin 3) :
    ∑ l, tangentPart κ q j l * angularComplement κ q k l = 0 := by
  simp [angularComplement,mul_sub,Finset.sum_sub_distrib,tangent_product]

theorem complement_product (κ : ℝ) (q : Space) (j k : Fin 3) :
    ∑ l, angularComplement κ q j l * angularComplement κ q k l = angularComplement κ q j k := by
  have h : (∑ l, angularComplement κ q j l * angularComplement κ q k l) =
      angularComplement κ q k j - ∑ l, tangentPart κ q j l * angularComplement κ q k l := by
    simp [angularComplement,sub_mul,Finset.sum_sub_distrib]
  rw [h,orthogonal_parts,sub_zero]
  simp [angularComplement,eq_comm (a:=j) (b:=k),tangent_symm κ q j k]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeAxis

/-! # Explicit factorization of the angular momentum covariance -/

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

variable {j k l : Fin 3}


/-- Coordinate diffusion matrix, evaluated at the SI momentum phase.
Columns correspond to rotations around the three Cartesian axes. -/
def sigma (y : SI.System W) (i : Fin 4) (j l : Fin 3) (x : State) :=
  Real.sqrt (2 * frequency y i x) * axisVelocity l x.2.2 j

def diffusion (y : SI.System W) (i : Fin 4) (j k : Fin 3) (x : State) :=
  ∑ l, sigma y i j l x * sigma y i k l x

theorem sigma_radial (y : SI.System W) (i : Fin 4) (l : Fin 3) (x : State) :
    ∑ j, x.2.2 j * sigma y i j l x = 0 := by
  fin_cases l <;> simp [sigma,axisVelocity,Fin.sum_univ_three] <;> ring

theorem axis_tensor (j k : Fin 3) (q : Space) :
    ∑ l, axisVelocity l q j * axisVelocity l q k =
      (if j = k then ‖q‖^2 else 0) - q j * q k := by
  fin_cases j <;> fin_cases k <;>
    simp [axisVelocity,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] <;> ring

theorem diffusion_eq (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (j k : Fin 3) :
    diffusion y i j k = rateCov y i (momentumJet y i j) (momentumJet y i k) := by
  ext x
  have a : 0 ≤ frequency y i x := b x.2.2
  simp only [diffusion,sigma,rateCov,Transition.Jet.bracket,momentum_rot,← mul_assoc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_right_comm _ (axisVelocity l x.2.2 j), Real.mul_self_sqrt (mul_nonneg (by norm_num) a)]

/-- Twice the angular frequency times the squared momentum radius
times the tangential orthogonal projection, with zero at the origin. -/
theorem diffusion_tensor (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (j k : Fin 3) (x : State) :
    diffusion y i j k x =
      2 * frequency y i x * ((if j = k then ‖x.2.2‖^2 else 0) - x.2.2 j * x.2.2 k) := by
  simp only [diffusion_eq b,rateCov,Transition.Jet.bracket,momentum_rot,axis_tensor,mul_assoc]

theorem diffusion_trace (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (x : State) :
    ∑ j, diffusion y i j j x = 4 * frequency y i x * ‖x.2.2‖^2 := by
  simp [diffusion_tensor b,Fin.sum_univ_three,EuclideanSpace.real_norm_sq_eq]
  ring

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

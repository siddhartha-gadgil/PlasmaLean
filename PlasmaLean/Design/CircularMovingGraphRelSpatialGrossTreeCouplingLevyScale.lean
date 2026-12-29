/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyScalar

/-! # Scaling martingales and their conditional covariations -/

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

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

theorem scale (p : SquareMartingale ℱ μ X) (c : ℝ) : SquareMartingale ℱ μ (c • X) := by
  refine ⟨p.adapted.smul c,fun v => (p.square v).const_mul c,?_,?_⟩
  · filter_upwards [p.continuous] with z h
    exact h.const_mul c
  filter_upwards [p.initial] with z h
  simp [h]

theorem scale_left (p : Covariation ρ ℱ X Y g) (c : ℝ) :
    Covariation ρ ℱ (c • X) Y (c • g) := by
  refine ⟨scale p.left c,p.right,p.integrable.const_mul c,?_⟩
  intro v w a f d
  have r (z : Ω) : f z * ((c * X w z - c * X v z) * (Y w z - Y v z)) =
      c * (f z * ((X w z - X v z) * (Y w z - Y v z))) := by ring
  have u (z : Z) : f (ρ.base z) * (c * g z) = c * (f (ρ.base z) * g z) := by ring
  simp only [Pi.smul_apply,smul_eq_mul,r,u,integral_const_mul]
  rw [p.increments _ _ a _ d]

def project (B : Fin 3 → I → Ω → ℝ) (q : Space) : I → Ω → ℝ :=
  ∑ j : Fin 3, q j • B j

def Standard (μ : Measure Ω) (ℱ : Filtration I mΩ) (B : Fin 3 → I → Ω → ℝ) :=
  ∀ j k : Fin 3, Covariation (labClock μ) ℱ (B j) (B k) (fun _ => if j = k then 1 else 0)

variable {B : Fin 3 → I → Ω → ℝ}

theorem Standard.projection_row (d : Standard μ ℱ B) (q : Space) (k : Fin 3) :
    Covariation (labClock μ) ℱ (project B q) (B k) (fun _ => q k) := by
  have h := Covariation.sum Finset.univ (fun j => q j • B j)
    (fun j => q j • (fun _ : Ω × ℝ => if j = k then (1:ℝ) else 0))
    (d k k).right (fun j _ => scale_left (d j k) (q j))
  apply h.congr
  exact Eventually.of_forall fun _ => by simp [Finset.sum_apply]

theorem Standard.projection (d : Standard μ ℱ B) (q : Space) :
    Law μ ℱ (project B q) (‖q‖ ^ 2) := by
  have h := Covariation.sum Finset.univ (fun j => q j • B j)
    (fun j => q j • (fun _ : Ω × ℝ => q j)) (d.projection_row q 0).left
    (fun j _ => scale_left (d.projection_row q j).flip (q j))
  apply h.congr
  exact Eventually.of_forall fun _ => by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Finset.sum_apply,sq]

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

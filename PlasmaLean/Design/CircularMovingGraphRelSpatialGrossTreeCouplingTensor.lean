/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingTorque

/-! # Space-time tensor tests and their exact diffusion product rule -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

abbrev State := ℝ × PairSpace

def frequency (y : SI.System W) (i : Fin 4) (z : State) : ℝ := y.ν i ‖z.2.2‖

def tensor (y : SI.System W) (i : Fin 4) (α : ℝ → ℝ) (φ ψ : Space → ℝ) : Transition.Jet State :=
  (fun z => α z.1 * pairRead φ ψ z.2,
   fun z => deriv α z.1 * pairRead φ ψ z.2 + α z.1 * generator y i φ ψ z.1 z.2,
   fun z j => α z.1 * φ z.2.1 * rotation ψ z.2.2 j)

def pure (y : SI.System W) (i : Fin 4) : Set (Transition.Jet State) :=
  {u | ∃ α φ ψ, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ u = tensor y i α φ ψ}

def tests (y : SI.System W) (i : Fin 4) : Transition.Tests State :=
  Submodule.span ℝ (pure y i)

theorem tensor_mem (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    tensor y i α φ ψ ∈ tests y i :=
  Submodule.subset_span ⟨_,_,_,a,f,g,rfl⟩

theorem product_rule (y : SI.System W) (i : Fin 4)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (h : ContDiff ℝ ∞ θ) (k : ContDiff ℝ ∞ ξ)
    (t : ℝ) (z : PairSpace) :
    generator y i (φ*θ) (ψ*ξ) t z =
      pairRead φ ψ z * generator y i θ ξ t z + pairRead θ ξ z * generator y i φ ψ t z +
      2 * y.ν i ‖z.2‖ * φ z.1 * θ z.1 * ∑ j, rotation ψ z.2 j * rotation ξ z.2 j := by
  simp [generator,pairRead,
    fderiv_mul (f.differentiable (by simp) _) (h.differentiable (by simp) _),
    fderiv_mul (g.differentiable (by simp) _) (k.differentiable (by simp) _),
    y.scattering,lap_product g k]
  ring

theorem tensor_product (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (b : ContDiff ℝ ∞ β) (h : ContDiff ℝ ∞ θ) (k : ContDiff ℝ ∞ ξ) :
    Transition.Jet.product (frequency y i) (tensor y i α φ ψ) (tensor y i β θ ξ) =
      tensor y i (α*β) (φ*θ) (ψ*ξ) := by
  ext z j
  · simp [Transition.Jet.product,tensor,pairRead]
    ring
  · simp only [Transition.Jet.product,tensor,frequency,Transition.Jet.bracket,
      product_rule y i f g h k,deriv_mul (a.differentiable (by simp) _)
        (b.differentiable (by simp) _),pairRead,Pi.mul_apply,Fin.sum_univ_three]
    ring
  simp [Transition.Jet.product,tensor,pairRead,rotation_product g k]
  ring

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

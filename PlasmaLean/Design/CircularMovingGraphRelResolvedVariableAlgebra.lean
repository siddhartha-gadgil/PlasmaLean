/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableApprox

/-! # Smooth momentum tests with once differentiable position factors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

def scaled (y : SI.System W) (i : Fin 4) : Set (Gross.Transition.Jet Gross.Tree.Kinetic.State) :=
  {w | ∃ (φ : Space → ℝ) (u : Gross.Transition.Jet Gross.Tree.Kinetic.State),
    ContDiff ℝ 1 φ ∧ u ∈ tests y i ∧ w = Jet.product (frequency y i) (scalar i φ) u}

def wide (y : SI.System W) (i : Fin 4) : Gross.Transition.Tests Gross.Tree.Kinetic.State :=
  Submodule.span ℝ (scaled y i)

theorem left_one (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) (y : SI.System W)
    (i : Fin 4) : Jet.product (frequency y i) (scalar i 1) u = u := by
  ext s j <;> simp [Jet.product,scalar,Jet.bracket]

theorem base (h : u ∈ tests y i) : u ∈ scaled y i :=
  ⟨1,u,contDiff_const,h,(left_one _ _ _).symm⟩

theorem includes (h : u ∈ tests y i) : u ∈ wide y i := Submodule.subset_span (base h)

theorem scalar_mem (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ 1 φ) :
    scalar i φ ∈ wide y i := by
  refine Submodule.subset_span ⟨φ,_,a,(Kinetic.closed y i).one,?_⟩
  ext s j <;> simp [Jet.product,Jet.constant,Jet.bracket]

theorem product_rule (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ 1 φ) (b : ContDiff ℝ 1 ψ)
    (u v : Gross.Transition.Jet Gross.Tree.Kinetic.State) :
    Jet.product (frequency y i) (Jet.product (frequency y i) (scalar i φ) u)
      (Jet.product (frequency y i) (scalar i ψ) v) =
    Jet.product (frequency y i) (scalar i (φ*ψ)) (Jet.product (frequency y i) u v) := by
  ext s j <;> simp [Jet.product,Jet.bracket,scalar,Fin.sum_univ_three,
    fderiv_mul (a.differentiable one_ne_zero _) (b.differentiable one_ne_zero _)] <;> ring

theorem closed (y : SI.System W) (i : Fin 4) :
    Gross.Transition.Closed (wide y i) (frequency y i) := by
  apply closed_span (base (Kinetic.closed y i).one)
  rintro _ ⟨φ,u,a,h,rfl⟩ _ ⟨ψ,v,b,j,rfl⟩
  exact ⟨_,_,a.mul b,(Kinetic.closed y i).mul u h v j,product_rule y i a b u v⟩

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

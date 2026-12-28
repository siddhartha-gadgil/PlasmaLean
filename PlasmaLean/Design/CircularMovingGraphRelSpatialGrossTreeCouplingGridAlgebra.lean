/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSnapshots
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Separation by the scalar kinetic jet algebra on the compact phase support -/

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

/-- Restrictions of scalar jet values to an arbitrary phase set. -/
def algebra (y : SI.System W) (i : Fin 4) (E : Set State) : Subalgebra ℝ C(E,ℝ) where
  carrier := {f | ∃ u ∈ tests y i, ∀ z : E, f z = u.1 z.val}
  mul_mem' := by
    rintro f g ⟨u,h,e⟩ ⟨v,k,l⟩
    exact ⟨_,(closed y i).mul _ h _ k,fun z => congrArg₂ (· * ·) (e z) (l z)⟩
  one_mem' := ⟨_,(closed y i).one,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨u,h,e⟩ ⟨v,k,l⟩
    exact ⟨_,(tests y i).add_mem h k,fun z => congrArg₂ (· + ·) (e z) (l z)⟩
  zero_mem' := ⟨0,(tests y i).zero_mem,fun _ => rfl⟩
  algebraMap_mem' := fun c => ⟨_,(tests y i).smul_mem c (closed y i).one,fun z =>
    (mul_one c).symm⟩

/-- The seven time, position and momentum coordinates alone separate
all distinct points of the phase chamber. -/
theorem algebra_separates (y : SI.System W) (i : Fin 4) (E : Set State) :
    (algebra y i E).SeparatesPoints := by
  intro x z k
  by_contra! h
  have j (u : Transition.Jet State) (m : u ∈ tests y i) (c : Continuous u.1) :
      u.1 x.val = u.1 z.val := by
    let f : C(E,ℝ) := ⟨fun w => u.1 w.val,c.comp continuous_subtypeVal⟩
    have b : f ∈ algebra y i E := ⟨u,m,fun _ => rfl⟩
    exact h f ⟨f,b,rfl⟩
  have c (r : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x r) :=
    (EuclideanSpace.proj (𝕜:=ℝ) r).contDiff
  apply k
  apply Subtype.ext
  apply Prod.ext (j _ (time_mem y i (α:=id) contDiff_id) continuous_fst)
  apply Prod.ext
  · apply PiLp.ext
    intro r
    simpa [tensor,pairRead] using j _
      (tensor_mem y i (α:=1) (ψ:=1) contDiff_const (c r) contDiff_const)
      (tensor_cont y i contDiff_const (c r) contDiff_const)
  apply PiLp.ext
  intro r
  simpa [tensor,pairRead] using j _
    (tensor_mem y i (α:=1) (φ:=1) contDiff_const contDiff_const (c r))
    (tensor_cont y i contDiff_const contDiff_const (c r))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

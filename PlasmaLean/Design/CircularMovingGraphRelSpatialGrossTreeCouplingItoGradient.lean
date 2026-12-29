/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoIsometry

/-! # Continuous momentum gradients represent every angular test derivative -/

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

/-- A continuous covector with the specified values on the three
infinitesimal rotations. Only its tangential action enters the noise. -/
structure AngularGradient (u : Transition.Jet State) (G : Fin 3 → State → ℝ) : Prop where
  continuous : ∀ j, Continuous (G j)
  rotates : ∀ x l, u.2.2 x l = ∑ j, G j x * axisVelocity l x.2.2 j

def tensorGrad (α : ℝ → ℝ) (φ ψ : Space → ℝ) (j : Fin 3) (x : State) :=
  α x.1 * φ x.2.1 * fderiv ℝ ψ x.2.2 (EuclideanSpace.single j 1)

theorem coordinate_split (d : Space →L[ℝ] ℝ) (q : Space) :
    d q = ∑ j, d (EuclideanSpace.single j 1) * q j := by
  have e : (∑ j, q j • EuclideanSpace.single j (1:ℝ)) = q := by
    ext k
    simp [Pi.single_apply]
  calc
    d q = d (∑ j, q j • EuclideanSpace.single j (1:ℝ)) := congrArg d e.symm
    _ = _ := by simp [map_sum,mul_comm]

theorem tensor_gradient (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (h : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ) :
    AngularGradient (tensor y i α φ ψ) (tensorGrad α φ ψ) := by
  constructor
  · intro j
    exact ((a.continuous.comp continuous_fst).mul
      (h.continuous.comp continuous_snd.fst)).mul
      (((k.continuous_fderiv (by simp)).comp continuous_snd.snd).clm_apply continuous_const)
  intro x l
  simp only [tensorGrad,tensor,rotation,axis_first (k.of_le (by simp)),
    coordinate_split (fderiv ℝ ψ x.2.2) (axisVelocity l x.2.2),Finset.mul_sum,mul_assoc]

theorem angular_gradient (j : u ∈ tests y i) : ∃ G, AngularGradient u G := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨α,φ,ψ,a,f,g,rfl⟩ := h
    exact ⟨_,tensor_gradient y i a f g⟩
  | zero =>
    exact ⟨0,fun _ => continuous_const,fun x l => by simp⟩
  | add x y _ _ h k =>
    obtain ⟨G,g⟩ := h
    obtain ⟨H,p⟩ := k
    refine ⟨G+H,fun j => (g.continuous j).add (p.continuous j),?_⟩
    intro z l
    simp [g.rotates,p.rotates,add_mul,Finset.sum_add_distrib]
  | smul c x _ a =>
    obtain ⟨G,g⟩ := a
    refine ⟨c • G,fun j => (continuous_const (y:=c)).mul (g.continuous j),?_⟩
    intro z l
    simp [g.rotates,Finset.mul_sum,mul_assoc]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

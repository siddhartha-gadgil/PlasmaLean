/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingKernels

/-! # Conditional laws anchored at the full incoming SI phase state -/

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
variable {K L : Kernel State State}

/-- A single pair of transition kernels realizes all moments and both
physical marginals over the indicated pulse interval. -/
structure Conditional (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ)
    (K L : Kernel State State) : Prop where
  regular : Regular D
  ordered : r ≤ s
  endpoint : IsMarkovKernel K
  occupation : IsFiniteKernel L
  bound : ∀ x, L x univ ≤ ENNReal.ofReal (s-r)
  equation : Transition.Forward (tests y i) (incoming D y i r s) (outgoing D y i r s)
    (occupied D y i r s)
  laws : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
    (occupied D y i r s) (incoming D y i r s ⊗ₘ K) (incoming D y i r s ⊗ₘ L)

/-- Realization uses the exact SI chamber and signed source on the slab. -/
theorem conditional (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) :
    ∃ K L, Conditional D y i r s K L := by
  have := incoming_finite d y i r s
  obtain ⟨P,Q,z⟩ := slab d p b j k l
  obtain ⟨K,L,h,e,u,v,w⟩ := z.kernels ENNReal.ofReal_ne_top (input_bound z d l)
  exact ⟨K,L,d,l,h,e,u,forward d p j k l,v.symm ▸ w.symm ▸ z⟩

/-- For each finite linear combination of smooth tensors, the same two
kernels give its conditional integrated generator identity at almost
every input. The exceptional set here may depend on the tensor. -/
theorem Conditional.dynkin (p : Conditional D y i r s K L)
    {u : Transition.Jet State} (h : u ∈ tests y i) :
    ∀ᵐ x ∂incoming D y i r s, Integrable u.1 (K x) ∧ Integrable u.2.1 (L x) ∧
      (∫ z, u.1 z ∂K x) - u.1 x = ∫ z, u.2.1 z ∂L x := by
  have := p.endpoint
  have := p.occupation
  have := incoming_finite p.regular y i r s
  have := outgoing_finite p.regular y i r s
  obtain ⟨a,_,b⟩ := p.equation.regular _ h
  have m := compact p.regular y i r s
  have j := compact_int m (incoming_inside p.regular y i p.ordered) a
  have k := compact_int m (outgoing_inside p.regular y i p.ordered) a
  obtain ⟨v,e⟩ := Transition.kernel_integrable rfl p.laws.final k
  obtain ⟨w,f⟩ := Transition.kernel_integrable rfl p.laws.occupation b
  refine v.and (w.and ?_)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (f:=fun x => (∫ z, u.1 z ∂K x) - u.1 x)
    (g:=fun x => ∫ z, u.2.1 z ∂L x) (fun _ _ _ => (e.sub j).integrableOn)
    (fun _ _ _ => f.integrableOn)
  intro U m _
  rw [integral_sub e.restrict j.restrict,
    ← Transition.kernel_set rfl p.laws.final k m,
    ← Transition.kernel_set rfl p.laws.occupation b m]
  exact restricted p.laws h m

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

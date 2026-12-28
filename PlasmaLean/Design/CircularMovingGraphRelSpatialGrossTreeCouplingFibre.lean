/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingConditional

/-! # Conditional first moments and relativistic support for the two transition kernels -/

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

/-- Kernel marginals reproduce the measured terminal and occupancy laws. -/
theorem Conditional.marginals (p : Conditional D y i r s K L) :
    K ∘ₘ incoming D y i r s = outgoing D y i r s ∧
    L ∘ₘ incoming D y i r s = occupied D y i r s := by
  have := p.endpoint
  have := p.occupation
  have := incoming_finite p.regular y i r s
  exact ⟨(Measure.snd_compProd _ _).symm.trans p.laws.final,
    (Measure.snd_compProd _ _).symm.trans p.laws.occupation⟩

/-- Both conditional laws stay in the chamber and the future light
cone of the sampled initial state. -/
theorem Conditional.support (p : Conditional D y i r s K L) :
    ∀ᵐ x ∂incoming D y i r s, x ∈ chamber D y i r s ∧
      (∀ᵐ z ∂K x, z ∈ chamber D y i r s ∧ causal (x,z)) ∧
      (∀ᵐ z ∂L x, z ∈ chamber D y i r s ∧ causal (x,z)) := by
  have := p.endpoint
  have := p.occupation
  have := incoming_finite p.regular y i r s
  have h : MeasurableSet {z | z.2 ∈ chamber D y i r s ∧ causal z} := by
    change MeasurableSet ((Prod.snd : State × State → State) ⁻¹' chamber D y i r s ∩
      ({z | z.1.1 ≤ z.2.1} ∩ {z | ‖z.2.2.1 - z.1.2.1‖ ≤ SI.light * (z.2.1 - z.1.1)}))
    refine ((compact p.regular y i r s).measurableSet.preimage measurable_snd).inter ?_
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  obtain ⟨a,b⟩ := ae_add_measure_iff.mp (causal_ae p.laws p.regular p.ordered)
  have k := (endpoints p.laws p.regular p.ordered).and a
  have j := (visits p.laws p.regular p.ordered).and b
  exact (incoming_inside p.regular y i p.ordered).and
    (((Measure.ae_compProd_iff h).mp (k.mono fun _ l => ⟨l.1.2,l.2⟩)).and
      ((Measure.ae_compProd_iff h).mp (j.mono fun _ l => ⟨l.1.2,l.2⟩)))

/-- Conditional occupation mass is the mean lifetime of that input. -/
theorem Conditional.lifetime (p : Conditional D y i r s K L) :
    ∀ᵐ x ∂incoming D y i r s, (L x).real univ = ∫ z, z.1 - x.1 ∂K x := by
  have := p.endpoint
  filter_upwards [p.dynkin (time_mem y i (α:=id) contDiff_id)] with x e
  have h : Integrable (fun z : State => z.1) (K x) := e.1
  rw [integral_sub h (integrable_const _),integral_const,probReal_univ (μ:=K x),one_smul]
  simpa [integral_const,smul_eq_mul] using e.2.2.symm

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

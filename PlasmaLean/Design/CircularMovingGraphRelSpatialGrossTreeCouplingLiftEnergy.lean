/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftStep

/-! # Exact terminal energy of differences between stochastic sums -/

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

theorem Covariation.terminal (p : Covariation ρ ℱ X Y g) :
    (∫ z, X clockEnd z * Y clockEnd z ∂μ) = ∫ z, g z ∂ρ.law := by
  have a : clockZero ≤ clockEnd := clockEnd.property.1
  have h := p.increments _ _ a _ (Multiplier.one ℱ μ clockZero)
  simp only [Pi.one_apply,one_mul] at h
  have e : ρ.span clockZero clockEnd =ᵐ[ρ.law] univ :=
    eventuallyEqSet_univ.mpr ρ.time
  rw [setIntegral_congr_set e,setIntegral_univ] at h
  apply Eq.trans _ h
  apply integral_congr_ae
  filter_upwards [p.left.initial,p.right.initial] with z l r
  simp only [l,r,Pi.zero_apply,sub_zero]

theorem Covariation.weighted_pair [IsFiniteMeasure μ] (p : Covariation ρ ℱ X Y g)
    (F H : I → Ω → ℝ) (d : ∀ v, Multiplier ℱ μ v (F v))
    (e : ∀ v, Multiplier ℱ μ v (H v)) (n m : ℕ) :
    Covariation ρ ℱ (Stochastic.sums X F n) (Stochastic.sums Y H m)
      (ρ.leftValue H m * (ρ.leftValue F n * g)) :=
  ((p.sums F d n).flip.sums H e m).flip

theorem Covariation.difference [IsFiniteMeasure μ] (p : Covariation ρ ℱ X X g)
    (F H : I → Ω → ℝ) (d : ∀ v, Multiplier ℱ μ v (F v))
    (e : ∀ v, Multiplier ℱ μ v (H v)) (n m : ℕ) :
    Covariation ρ ℱ (Stochastic.sums X F n - Stochastic.sums X H m)
      (Stochastic.sums X F n - Stochastic.sums X H m)
      (fun z => (ρ.leftValue F n z - ρ.leftValue H m z)^2 * g z) := by
  apply (((p.weighted_pair F F d d n n).sub (p.weighted_pair H F e d m n)).flip.sub
    ((p.weighted_pair F H d e n m).sub (p.weighted_pair H H e e m m)).flip).congr
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

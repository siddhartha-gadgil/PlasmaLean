/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftMultiplier

/-! # Linear operations on conditional covariation densities -/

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

theorem SquareMartingale.add (p : SquareMartingale ℱ μ X) (q : SquareMartingale ℱ μ Y) :
    SquareMartingale ℱ μ (X+Y) := by
  refine ⟨p.adapted.add q.adapted,fun _ => (p.square _).add (q.square _),?_,?_⟩
  · filter_upwards [p.continuous,q.continuous] with z a b
    exact a.add b
  exact (p.initial.add q.initial).trans (by rw [add_zero])

theorem SquareMartingale.neg (p : SquareMartingale ℱ μ X) :
    SquareMartingale ℱ μ (-X) := by
  refine ⟨p.adapted.neg,fun _ => (p.square _).neg,?_,?_⟩
  · filter_upwards [p.continuous] with z a
    exact a.neg
  exact p.initial.neg.trans (by rw [neg_zero])

theorem Covariation.congr (p : Covariation ρ ℱ X Y g) (e : g =ᵐ[ρ.law] k) :
    Covariation ρ ℱ X Y k := by
  refine ⟨p.left,p.right,p.integrable.congr e,?_⟩
  intro v w a f d
  rw [p.increments _ _ a _ d]
  exact integral_congr_ae (ae_restrict_of_ae (EventuallyEq.rfl.mul e))

theorem Covariation.add (p : Covariation ρ ℱ X Y g) (q : Covariation ρ ℱ U Y k) :
    Covariation ρ ℱ (X+U) Y (g+k) := by
  refine ⟨p.left.add q.left,p.right,p.integrable.add q.integrable,?_⟩
  intro v w a f d
  have e := p.right.change_two v w
  have h := d.integrable ((p.left.change_two v w).integrable_mul e)
  have l := d.integrable ((q.left.change_two v w).integrable_mul e)
  simp only [Pi.add_apply,add_sub_add_comm (X w _) (U w _) (X v _) (U v _),add_mul,mul_add]
  exact (integral_add h l).trans ((congrArg₂ (· + ·)
    (p.increments _ _ a _ d) (q.increments _ _ a _ d)).trans
    (integral_add (d.lifted p.integrable).integrableOn
      (d.lifted q.integrable).integrableOn).symm)

theorem Covariation.neg (p : Covariation ρ ℱ X Y g) : Covariation ρ ℱ (-X) Y (-g) := by
  refine ⟨p.left.neg,p.right,p.integrable.neg,?_⟩
  intro v w a f d
  have e (z : Ω) : -X w z - -X v z = -(X w z - X v z) := by ring
  simp only [Pi.neg_apply,e,neg_mul,mul_neg,integral_neg]
  rw [p.increments _ _ a _ d]

theorem Covariation.sub (p : Covariation ρ ℱ X Y g) (q : Covariation ρ ℱ U Y k) :
    Covariation ρ ℱ (X-U) Y (g-k) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

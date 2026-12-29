/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductClock

/-! # Conditional covariance in laboratory-time integral form -/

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
variable {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {𝒢 : Filtration I mΩ'} {B : I → Ω' → ℝ} {r : Ω × ℝ → ℝ}

theorem lab_weighted [IsFiniteMeasure μ] (d : Integrable r (μ.prod labTime))
    (m : Multiplier ℱ μ v f) (w : I) :
    (∫ z in (labClock μ).span v w, f z.1 * r z ∂(labClock μ).law) =
      ∫ z, f z * ∫ t in Ioc v.val w.val, r (z,t) ∂volume ∂μ := by
  have e := m.lifted (ρ:=labClock μ) d
  apply (lab_integral (r:=fun z => f z.1 * r z) e v w).trans
  exact integral_congr_ae (Eventually.of_forall fun z =>
    integral_const_mul (μ:=volume.restrict (Ioc v.val w.val)) (f z) (fun t => r (z,t)))

theorem Covariation.lab [IsFiniteMeasure μ] (p : Covariation (labClock μ) ℱ X Y r)
    (h : v ≤ w) (m : Multiplier ℱ μ v f) :
    (∫ z, f z * ((X w z - X v z) * (Y w z - Y v z)) ∂μ) =
      ∫ z, f z * ∫ t in Ioc v.val w.val, r (z,t) ∂volume ∂μ :=
  (p.increments _ _ h _ m).trans (lab_weighted p.integrable m _)

theorem lab_criterion [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (q : SquareMartingale ℱ μ Y) (a : Integrable r (μ.prod labTime))
    (h : ∀ v w : I, v ≤ w → ∀ f, Multiplier ℱ μ v f →
      (∫ z, f z * ((X w z - X v z) * (Y w z - Y v z)) ∂μ) =
        ∫ z, f z * ∫ t in Ioc v.val w.val, r (z,t) ∂volume ∂μ) :
    Covariation (labClock μ) ℱ X Y r :=
  ⟨p,q,a,fun _ _ e _ b => (h _ _ e _ b).trans (lab_weighted a b _).symm⟩

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

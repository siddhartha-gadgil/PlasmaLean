/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralInitial

/-! # Weak SDE in the presence of an initial tag -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


open Stochastic

namespace Tags

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I}
    {f : Enlarged × Y → ℝ} {X Z : I → Enlarged → ℝ}


/-- A weak SDE after revealing an arbitrary additional initial record.
The record may be an entire incident pair or a further daughter path. -/
structure Conditional  (y : SI.System W) (i : Fin 4) (U : Fin 3 → I → Enlarged → ℝ)
    (Q : Measure (Enlarged × Y)) : Prop where
  standard : Levy.Standard Q (past Y) (fun k => liftLeft Y (U k))
  gaussian : ∀ t v : I, ∀ e : t ≤ v, ∀ E : Set (Enlarged × Y),
    MeasurableSet[(past Y) t] E →
    (Q.restrict E).map (Levy.increment U t v ∘ Prod.fst) =
      Q E • Levy.normal e
  integral : ∀ j, SquareRow (labClock Q) (past Y) (fun k => liftLeft Y (U k))
    (fun k => extendedSigma y i j k ∘ Prod.map Prod.fst id)
    (liftLeft Y (original (noise y i j)))
  equation : ∀ᵐ z ∂Q, Motion y i z.1.1 ∧
    IntegrableOn (pathDrift y i z.1.1) (lived z.1.1) ∧
    ∀ v w : I, v ≤ w →
      particleMomentum z.1.1 w.val - particleMomentum z.1.1 v.val =
        (∫ t in Ioc v.val w.val ∩ lived z.1.1, pathDrift y i z.1.1 t) +
          (pathNoise y i w z.1.1 - pathNoise y i v z.1.1)


theorem conditional (p : WeakSDE D y i F U) : Conditional y i U (tagged F K) := by
  have := p.finite
  have h : Levy.Standard (enlargedLaw F) enlargedPast U := p.driver
  exact ⟨standard h,fun _ _ e _ v => brownian h e v,
    fun j => completion h (p.integral j),inherits p.equation_on_product⟩

end Tags
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

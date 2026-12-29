/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAverage

/-! # Martingales and brackets in the history enlarged filtration -/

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


variable [IsFiniteMeasure F]

theorem clock_preserving : MeasurePreserving (Prod.map Prod.fst id)
    (labClock (tagged F K)).law (labClock (enlargedLaw F)).law :=
  let _ := tagged_finite F K
  preserving.prod (MeasurePreserving.id labTime)

theorem inherits {P : Enlarged → Prop} (h : ∀ᵐ z ∂enlargedLaw F, P z) :
    ∀ᵐ z ∂tagged F K, P z.1 :=
  (preserving.quasiMeasurePreserving).ae h

theorem square (a : SquareMartingale enlargedPast (enlargedLaw F) X) :
    SquareMartingale (past Y) (tagged F K) (liftLeft Y X) := by
  have := tagged_finite F K
  have b : StronglyAdapted (past Y) (liftLeft Y X) :=
    fun v => ((a.adapted.stronglyAdapted v).measurable.comp (left Y v)).stronglyMeasurable
  refine square_criterion b (fun v => (a.square v).comp_measurePreserving preserving)
    (inherits a.continuous) (inherits a.initial) ?_
  intro u v e f m
  exact (weighted m (a.adapted.integrable v)).trans
    ((a.weighted e (averaged m)).trans (weighted m (a.adapted.integrable u)).symm)

theorem bracket {r : Enlarged × ℝ → ℝ}
    (p : Covariation (labClock (enlargedLaw F)) enlargedPast X Z r) :
    Covariation (labClock (tagged F K)) (past Y) (liftLeft Y X) (liftLeft Y Z)
      (r ∘ Prod.map Prod.fst id) := by
  have := tagged_finite F K
  have e := (clock_preserving (K:=K) (F:=F)).integrable_comp p.integrable.aestronglyMeasurable
  refine lab_criterion (square p.left) (square p.right) (e.mpr p.integrable) ?_
  intro u v h f m
  have a := (p.left.change_two u v).integrable_mul (p.right.change_two u v)
  exact (weighted m a).trans
    ((p.lab h (averaged m)).trans (weighted m (lab_integrable p.integrable u v)).symm)

theorem standard (a : Levy.Standard (enlargedLaw F) enlargedPast U) :
    Levy.Standard (tagged F K) (past Y) (fun j => liftLeft Y (U j)) :=
  fun j k => bracket (a j k)

theorem brownian (a : Levy.Standard (enlargedLaw F) enlargedPast U)
    (e : t ≤ v) {E : Set (Enlarged × Y)} (h : MeasurableSet[past Y t] E) :
    ((tagged F K).restrict E).map (Levy.increment U t v ∘ Prod.fst) =
      tagged F K E • Levy.normal e :=
  let _ := tagged_finite F K
  (standard (K:=K) a).brownian e h

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

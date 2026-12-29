/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagSquare

/-! # Transporting predictable approximations and their square means -/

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

theorem multiplier {g : Enlarged → ℝ} (a : Multiplier enlargedPast (enlargedLaw F) t g) :
    Multiplier (past Y) (tagged F K) t (g ∘ Prod.fst) := by
  obtain ⟨C,h⟩ := a.bound
  exact ⟨a.adapted.comp_measurable (left Y t),C,inherits h⟩

theorem approximation {A : ℕ → I → Enlarged → ℝ} {r : Enlarged × ℝ → ℝ}
    (h : Approximation (labClock (enlargedLaw F)) enlargedPast A r) :
    Approximation (labClock (tagged F K)) (past Y) (fun n => liftLeft Y (A n))
      (r ∘ Prod.map Prod.fst id) := by
  have a := (clock_preserving (K:=K) (F:=F)).quasiMeasurePreserving
  obtain ⟨C,c⟩ := h.bounded
  exact ⟨fun n v => multiplier (h.past n v),⟨C,a.ae c⟩,a.ae h.limit⟩

theorem lp {g : Enlarged → ℝ} (a : MemLp g 2 (enlargedLaw F))
    (h : MemLp (g ∘ Prod.fst) 2 (tagged F K)) :
    Lp.compMeasurePreserving Prod.fst preserving (a.toLp g) = h.toLp _ := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ preserving).trans
    (EventuallyEq.trans (inherits a.coeFn_toLp) h.coeFn_toLp.symm)

theorem mean {A : ℕ → I → Enlarged → ℝ}
    (h : MeanLimit (enlargedLaw F) A X) (a : ∀ n t, MemLp (A n t) 2 (enlargedLaw F)) :
    MeanLimit (tagged F K) (fun n => liftLeft Y (A n)) (liftLeft Y X) := by
  refine ⟨fun t => (h.square t).comp_measurePreserving preserving,?_⟩
  intro t b
  have k := (Lp.isometry_compMeasurePreserving (p:=2) (E:=ℝ)
    (preserving (K:=K) (F:=F))).continuous.tendsto ((h.square t).toLp _)
  have e := k.comp (h.limit t (fun n => a n t))
  rw [lp (h.square t) ((h.square t).comp_measurePreserving preserving)] at e
  exact e.congr' (Eventually.of_forall fun n => lp (a n t) (b n))

theorem sums_left (Y : Type) (X Z : I → Enlarged → ℝ) (n : ℕ) :
    sums (liftLeft Y X) (liftLeft Y Z) n = liftLeft Y (sums X Z n) := by
  funext t z
  simp only [sums,liftLeft,Finset.sum_apply]
  rfl

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovEvent

/-! # A joint martingale law with exact continuous angular covariance -/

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

/-- Every pair of test martingales on a single physical process has the
prescribed covariance, both as a continuous product compensator and
as a conditional moment identity on the whole earlier filtration. -/
structure Covariant (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop
    extends Controlled D y i P where
  second : ∀ u ∈ tests y i, ∀ v, MemLp (realCorrected u v) 2 P
  rate : ∀ u ∈ tests y i, ∀ u' ∈ tests y i, Measurable (rateCov y i u u') ∧
    Integrable (rateCov y i u u') (occupied D y i 0 10)
  product : ∀ u ∈ tests y i, ∀ u' ∈ tests y i, Martingale (continuousCov y i u u') available P ∧
    ∀ᵐ z ∂P, (∀ v : I, continuousCov y i u u' v z =
        realCorrected u v z * realCorrected u' v z - along (rateCov y i u u') 0 v.val z) ∧
      Continuous (fun v : I => continuousCov y i u u' v z)
  covariance : ∀ u ∈ tests y i, ∀ u' ∈ tests y i, ∀ v w : I, v ≤ w →
    ∀ V : Set Book, MeasurableSet[available v] V →
    (∫ z in V, (realCorrected u w z - realCorrected u v z) *
      (realCorrected u' w z - realCorrected u' v z) ∂P) =
      ∫ z in V, along (rateCov y i u u') v.val w.val z ∂P

theorem Ledger.covariant (p : Ledger D y i univ P Q) (r : KineticBalance D y i R) :
    Covariant D y i P :=
  ⟨p.path_control r,fun _ => p.real_two,fun _ j _ => p.rate_regular j,
    fun _ j _ k => ⟨p.covariance_martingale j k,p.covariance_value j k⟩,
    fun _ j _ k _ _ h _ m => p.covariance_exact j k h m⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

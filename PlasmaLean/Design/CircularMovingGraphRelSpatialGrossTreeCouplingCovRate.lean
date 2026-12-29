/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathControlRecord

/-! # The physical angular covariance rate as an integrable signed observable -/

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

/-- Rate of quadratic covariation specified by the angular generator.
The factor two corresponds to the coefficient of the angular Laplacian. -/
def rateCov (y : SI.System W) (i : Fin 4) (u v : Transition.Jet State) (x : State) :=
  2 * Transition.Jet.bracket (frequency y i) u v x

theorem rateCov_product (y : SI.System W) (i : Fin 4) (u v : Transition.Jet State) :
    rateCov y i u v =
      fun x => (Transition.Jet.product (frequency y i) u v).2.1 x -
        (u.1 x * v.2.1 x + v.1 x * u.2.1 x) := by
  ext x
  simp only [rateCov,Transition.Jet.product]
  ring

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The formal angular covariance is an integrable Borel function
against the measured phase law, even for singular scattering rates. -/
theorem rate_regular (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    Measurable (rateCov y i u u') ∧ Integrable (rateCov y i u u') (occupied D y i 0 10) := by
  have v := (p.regularity ((closed y i).mul _ j _ k)).2
  have h := p.regularity j
  have q := p.regularity k
  rw [rateCov_product]
  refine ⟨v.1.sub ((h.1.measurable.mul q.2.1).add (q.1.measurable.mul h.2.1)),?_⟩
  have b {f g : State → ℝ} (c : Continuous f) (h : Integrable g (occupied D y i 0 10)) :
      Integrable (fun x => f x * g x) (occupied D y i 0 10) := by
    obtain ⟨C,m⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn c.continuousOn
    exact h.bdd_mul c.aestronglyMeasurable ((occupied_inside p.regular y i 0 10).mono m)
  exact v.2.sub ((b h.1 q.2.2).add (b q.1 h.2.2))

theorem rate_marked (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    Integrable (fun x => rateCov y i u u' x.2) Q := by
  have e := (p.rate_regular j k).2
  rw [← p.joint] at e
  exact e.comp_measurable measurable_snd

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

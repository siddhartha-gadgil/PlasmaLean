/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoClock

/-! # The error of one left-point momentum sum is a centered stochastic gain -/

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
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

def coefficient (G : Fin 3 → State → ℝ) (v : I) (j : Fin 3) (z : Book) :=
  G j (travel z v.val)

theorem Ledger.predictable (p : Ledger D y i univ P Q)
    (d : AngularGradient u G) (v : I) (j : Fin 3) :
    PastWeight P v (coefficient G v j) := by
  obtain ⟨C,b⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (d.continuous j).continuousOn
  refine ⟨((d.continuous j).measurable.comp (travel_adapted v).measurable).stronglyMeasurable,
    C,?_⟩
  filter_upwards [p.real_support] with z e
  exact b _ (e.1 _ v.property)

/-- The scalar left-point stochastic sum on one interval, integrated
against the three normalized Cartesian momentum martingales. -/
def itoStep (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ)
    (v w : I) (z : Book) :=
  ∑ j, G j (travel z v.val) * (noise y i j w z - noise y i j v z)

theorem Ledger.ito_cell (p : Ledger D y i univ P Q) (j : u ∈ tests y i)
    (d : AngularGradient u G) (v w : I) :
    LocalGain y i P v w (increment u v w - itoStep y i G v w)
      (residual y i u G (fun z => travel z.1 v.val)) := by
  have a (k : Fin 3) := LocalGain.weighted (w:=w) (momentum_test y i k)
    (p.predictable d v k).neg
  have h := (((LocalGain.weighted j (PastWeight.one P v)).add (a 0)).add (a 1)).add (a 2)
  convert h using 1
  · ext z
    simp only [increment,itoStep,Fin.sum_univ_three,coefficient,noise_sub,Pi.sub_apply,
      Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.one_apply]
    ring
  ext l z
  simp only [residual,weightedAmp,coefficient,Fin.sum_univ_three,Pi.neg_apply,
    Pi.one_apply,Pi.add_apply]
  ring

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

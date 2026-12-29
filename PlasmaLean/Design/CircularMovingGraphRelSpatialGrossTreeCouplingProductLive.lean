/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductTriple

/-! # Marked occupation as the live part of the laboratory product -/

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
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

def liveSet : Set (Book × ℝ) := {z | z.2 ∈ lived z.1}

theorem measurable_liveSet : MeasurableSet liveSet :=
  (measurableSet_lt ((measurable_pi_apply first).comp measurable_fst).fst
    measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_pi_apply last).comp measurable_fst).fst)

def sampleMark (z : Book × ℝ) : Marked := (z.1,travel z.1 z.2)

theorem sampleMark_meas : Measurable sampleMark :=
  measurable_fst.prodMk recovered_meas

theorem Ledger.live_occupation (p : Ledger D y i univ P Q) :
    ((P.prod labTime).restrict liveSet).map sampleMark = Q := by
  have := p.finite
  obtain ⟨J,h,_,d⟩ := p.disintegrate
  ext E m
  rw [Measure.map_apply sampleMark_meas m,Measure.restrict_apply (sampleMark_meas m),
    Measure.prod_apply ((sampleMark_meas m).inter measurable_liveSet),← d,
    Measure.compProd_apply m]
  apply lintegral_congr_ae
  filter_upwards [p.representation d,p.inside] with z k r
  have b : lived z ⊆ Ioc (0:ℝ) 10 := Ioc_subset_Ioc (r first).1.1 (r last).1.2
  have t : MeasurableSet (Prod.mk z ⁻¹' E) := measurable_prodMk_left m
  rw [k,Measure.map_apply (travel_meas z) t,Measure.restrict_apply ((travel_meas z) t),
    labTime,Measure.restrict_apply
      (measurable_prodMk_left ((sampleMark_meas m).inter measurable_liveSet))]
  exact congrArg volume (inter_eq_left.mpr (fun _ h => b h.2))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

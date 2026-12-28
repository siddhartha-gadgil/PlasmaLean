/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFinite

/-! # Uniform support and fixed total masses for the pair of history laws -/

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

/-- The compact ambient region containing all histories. -/
def vault (D : Set Space) (y : SI.System W) (i : Fin 4) : Set Book :=
  univ.pi (fun _ => chamber D y i 0 10)

/-- Compactness for the entire family of simultaneous observations. -/
theorem vault_compact (d : Regular D) (y : SI.System W) (i : Fin 4) :
    IsCompact (vault D y i) := isCompact_univ_pi fun _ => compact d y i 0 10
variable {S : Set Stamp}

namespace Ledger
variable (p : Ledger D y i S P Q)
include p

/-- Every observation is supported inside the joint compact region. -/
theorem support : ∀ᵐ w ∂P, w ∈ vault D y i := by
  filter_upwards [p.inside] with w h
  exact fun a _ => h a

/-- The initial supplemented snapshot fixes the mass of every history law. -/
theorem mass : P univ = snapshot D y i 0 univ := by
  have h := p.marginal first p.start
  rw [instant_first] at h
  rw [← h,Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,preimage_univ]

/-- The marked occupation has the exact total measured mass. -/
theorem total : Q univ = occupied D y i 0 10 univ := by
  rw [← p.joint,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]

/-- Every mark belongs to the pulse window. -/
theorem time : ∀ᵐ z ∂Q, z ∈ during 0 10 := by
  have h : ∀ᵐ z ∂Q.map Prod.snd, z.1 ∈ Ioo (0 : ℝ) 10 := by
    rw [p.joint]
    exact weighted_open p.regular y i _ _ _
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h] with z e
  exact ⟨e.1,e.2.le⟩

/-- The total occupation does not charge any history beyond the pulse
duration, including histories of particles with shorter lifetimes. -/
theorem bound : Q.map Prod.fst ≤ ENNReal.ofReal 10 • P := by
  have h := p.budget first p.start last p.finish (first_le last)
  rwa [instant_first,instant_last,Measure.restrict_eq_self_of_ae_mem p.time,sub_zero] at h

/-- The common compact phase region supports the marked history as well. -/
theorem marked_support : ∀ᵐ z ∂Q, z ∈ vault D y i ×ˢ chamber D y i 0 10 := by
  have h : ∀ᵐ w ∂Q.map Prod.fst, w ∈ vault D y i := by
    apply (Measure.absolutelyContinuous_of_le p.bound).ae_le
    change ∀ᵐ w ∂(ENNReal.ofReal 10 • P), w ∈ vault D y i
    rw [ae_iff,smul_apply,ae_iff.mp p.support,smul_zero]
  have j : ∀ᵐ z ∂Q.map Prod.snd, z ∈ chamber D y i 0 10 := by
    rw [p.joint]
    exact occupied_inside p.regular y i _ _
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h,
    ae_of_ae_map measurable_snd.aemeasurable j] with z a b
  exact ⟨a,b⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice

/-! # Integrability and domination on the dense kinetic law -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Almost-sure history assertions lift to the marked measure, since its
first marginal is dominated by the elapsed pulse times the history law. -/
theorem lift {A : Book → Prop} (h : ∀ᵐ z ∂P, A z) : ∀ᵐ z ∂Q, A z.1 := by
  have e := (Measure.absolutelyContinuous_of_le p.bound).trans Measure.smul_absolutelyContinuous
  exact ae_of_ae_map measurable_fst.aemeasurable (e.ae_le h)

/-- Generator integrability for the entire tensor span, on the marked law. -/
theorem regularity (j : u ∈ tests y i) :
    Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 (occupied D y i 0 10) := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨α,φ,ψ,a,f,g,rfl⟩ := h
    exact ⟨tensor_cont y i a f g,tensor_meas y i a f g,tensor_int p.regular y i a f g _ _⟩
  | zero => exact ⟨continuous_const,measurable_const,integrable_zero _ _ _⟩
  | add x y _ _ v w => exact ⟨v.1.add w.1,v.2.1.add w.2.1,v.2.2.add w.2.2⟩
  | smul c x _ v => exact ⟨continuous_const.smul v.1,measurable_const.smul v.2.1,
      v.2.2.smul c⟩

/-- Generator integrals on the marked law and all its windows are finite. -/
theorem drift_int (j : u ∈ tests y i) :
    Integrable (fun z => u.2.1 z.2) Q := by
  have h := (p.regularity j).2.2
  rw [← p.joint] at h
  exact h.comp_measurable measurable_snd

/-- Each phase test is integrable on each deterministic observation. -/
theorem value_int (j : u ∈ tests y i) (a : Stamp) :
    Integrable (fun z => u.1 (z a)) P := by
  have := snapshot_finite p.regular y i (instant a)
  have h := compact_int (compact p.regular y i 0 10)
    (snapshot_inside p.regular y i (show instant a ∈ I from a.property)) (p.regularity j).1
  rw [← p.marginal a (mem_univ _)] at h
  exact h.comp_measurable (measurable_pi_apply _)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLifeMark

/-! # Pathwise duration bounds from a conditional occupation kernel -/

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

/-- Phase observations in a half-open laboratory window. -/
def slot (r s : ℝ) : Set State := Prod.fst ⁻¹' Ioc r s

theorem slot_meas (r s : ℝ) : MeasurableSet (slot r s) := measurable_fst measurableSet_Ioc

/-- Conditional occupations bounded on every rational interval at once. -/
def Capacity (M : Measure State) : Prop :=
  ∀ a b : Stamp, a ≤ b →
    M (slot (instant a) (instant b)) ≤ ENNReal.ofReal (instant b - instant a)
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

/-- Disintegrate the marked measure over the full history, including
histories with zero elapsed lifetime. -/
theorem disintegrate :
    ∃ J : Kernel Book State, IsFiniteKernel J ∧
      (∀ z, J z univ ≤ ENNReal.ofReal 10) ∧ P ⊗ₘ J = Q := by
  have := p.finite
  have := p.marked
  exact Transition.disintegrate ENNReal.ofReal_ne_top p.bound

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- A window occupation is a conditional fibre integral over complete histories. -/
theorem fibre_integral (r s : ℝ) {V : Set Book} (m : MeasurableSet V) :
    ∫⁻ z in V, J z (slot r s) ∂P = Q (Prod.fst ⁻¹' V ∩ during r s) := by
  have := p.finite
  rw [← d,← Measure.compProd_apply_prod m (slot_meas r s)]
  rfl

/-- Domination of each history event implies almost-sure domination
of the conditional occupation in that window. -/
theorem fibre_bound (h : a ≤ b) :
    ∀ᵐ z ∂P, J z (slot (instant a) (instant b)) ≤ ENNReal.ofReal (instant b - instant a) := by
  have := p.finite
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (J.measurable_coe (slot_meas _ _))
  intro V m _
  have e := p.budget a (mem_univ _) b (mem_univ _) h V
  rw [Measure.map_apply measurable_fst m,Measure.restrict_apply (measurable_fst m),
    smul_apply,smul_eq_mul] at e
  rw [p.fibre_integral d _ _ m,setLIntegral_const]
  exact e

/-- The same conditional occupation satisfies every rational window
bound, with its time inside the lifetime of the given history. -/
theorem fibres : ∀ᵐ z ∂P, Capacity (J z) ∧
    ∀ᵐ x ∂J z, x.1 ∈ Ioc 0 10 ∩ Icc (z first).1 (z last).1 := by
  have := p.finite
  have x := p.time.and p.within_lifetime
  rw [← d] at x
  refine Filter.Eventually.and ?_ (Measure.ae_ae_of_ae_compProd x)
  unfold Capacity
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  by_cases h : a ≤ b
  · filter_upwards [p.fibre_bound d h] with z r
    exact fun _ => r
  exact ae_of_all _ fun _ e => (h e).elim

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

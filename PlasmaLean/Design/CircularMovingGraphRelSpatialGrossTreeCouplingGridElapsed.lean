/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridCapacity

/-! # Saturation of the clipped occupation budget in every interval -/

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
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- The conditional budget is bounded by the *actual* increase in the
phase clock. Pending births and past removals occupy no time. -/
theorem clipped_bound (h : a ≤ b) :
    ∀ᵐ z ∂P, J z (slot (instant a) (instant b)) ≤ ENNReal.ofReal ((z b).1 - (z a).1) := by
  filter_upwards [p.fibres d,p.inside,p.lifetimes,p.ordered] with z m k t e
  apply m.1.window (k a).1 (k b).1 (e _ _ h).1.1
  filter_upwards [m.2] with x r
  intro u
  have j : x.1 ∈ Ioc (instant a) (instant b) := u
  rw [t a,t b]
  exact ⟨r.1.1,max_le r.2.1 ((min_le_left _ _).trans j.1.le),
    (le_min j.2 r.2.2).trans (le_max_right _ _)⟩

/-- Averaging the bound gives exact equality by the time-test identity. -/
theorem clipped_mean (h : a ≤ b) :
    (∫⁻ z, J z (slot (instant a) (instant b)) ∂P) =
      ∫⁻ z, ENNReal.ofReal ((z b).1 - (z a).1) ∂P := by
  have := p.marked
  have j (a : Stamp) : Integrable (fun z => (z a).1) P :=
    p.value_int (time_mem y i (α:=id) contDiff_id) a
  have n : 0 ≤ᵐ[P] (fun z => (z b).1 - (z a).1) :=
    p.ordered.mono fun z r => sub_nonneg.mpr (r _ _ h).1.1
  have v := p.fibre_integral d (instant a) (instant b) MeasurableSet.univ
  rw [Measure.restrict_univ,preimage_univ,univ_inter] at v
  have k : Integrable (fun z => (z b).1 - (z a).1) P := (j b).sub (j a)
  rw [v,← ofReal_integral_eq_lintegral_ofReal k n,
    ← p.elapsed h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- No discrepancy remains after disintegration over the entire observed
history. The time law of almost every fibre is already fixed on each
rational interval by the clipped clocks. -/
theorem clipped_exact (h : a ≤ b) :
    ∀ᵐ z ∂P, J z (slot (instant a) (instant b)) = ENNReal.ofReal ((z b).1 - (z a).1) := by
  have := p.marked
  have v := p.fibre_integral d (instant a) (instant b) MeasurableSet.univ
  rw [Measure.restrict_univ] at v
  apply ae_eq_of_ae_le_of_lintegral_le (p.clipped_bound d h) _ _ (p.clipped_mean d h).symm.le
  · rw [v]
    exact measure_ne_top _ _
  · exact (((measurable_fst.comp (measurable_pi_apply b)).sub
      (measurable_fst.comp (measurable_pi_apply a))).ennreal_ofReal).aemeasurable

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridOptional

/-! # Conditioned test moments with an earlier anchor -/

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

/-- A continuous multiplier evaluated at any earlier instant may be
combined with an arbitrary observed event at the conditioning time. -/
theorem later (j : u ∈ tests y i) {v : State → ℝ} (l : Continuous v) :
    LaterMoment P Q (fun x z => v x * u.1 z) (fun x z => v x * u.2.1 z) := by
  have e := p.test j l
  refine ⟨e.value_int,e.rate_int,?_⟩
  intro a c d h k V m
  obtain ⟨f,q⟩ := event_known m
  let A := chamber D y i 0 10
  have r : IsCompact A := compact p.regular y i 0 10
  obtain ⟨C,o⟩ := r.exists_bound_of_continuousOn l.continuousOn
  let t : Book → ℝ := fun z => A.indicator v (z a)
  let w := V.indicator t
  have s : Measurable t := (l.measurable.indicator r.measurableSet).comp (measurable_pi_apply _)
  have b (z : Book) : ‖w z‖ ≤ max C 0 := by
    by_cases g : z ∈ V
    · rw [show w z = t z from indicator_of_mem g _]
      by_cases n : z a ∈ A
      · rw [show t z = v (z a) from indicator_of_mem n _]
        exact (o _ n).trans (le_max_left _ _)
      simp [t,n]
    simp [w,g]
  have R : ∀ᵐ z ∂P, w (through c z) = V.indicator (fun y => v (y a)) z := by
    filter_upwards [p.inside] with z g
    by_cases n : z ∈ V
    · rw [show w (through c z) = t (through c z) from indicator_of_mem ((q z).mpr n) _,
        indicator_of_mem n]
      change A.indicator v (z (min a c)) = _
      rw [min_eq_left h]
      exact indicator_of_mem (g a) _
    simp [w,q,n]
  have o₁ (a' : Stamp) :
      (fun z => w (through c z) * u.1 (z a')) =ᵐ[P]
        V.indicator (fun z => v (z a) * u.1 (z a')) := by
    filter_upwards [R] with z g
    by_cases n : z ∈ V <;> simp [g,n]
  have o₂ : (fun z : Marked => w (through c z.1) * u.2.1 z.2) =ᵐ[Q.restrict
      (during (instant c) (instant d))]
      (Prod.fst ⁻¹' V).indicator (fun z => v (z.1 a) * u.2.1 z.2) := by
    filter_upwards [ae_restrict_of_ae (p.lift R)] with z g
    by_cases n : z.1 ∈ V <;> simp [g,n]
  have a₀ := p.conditioned k j (show Measurable w from s.indicator f) b
  rwa [integral_congr_ae (o₁ d),integral_congr_ae (o₁ c),integral_congr_ae o₂,
    integral_indicator f,integral_indicator f,integral_indicator (measurable_fst f),
    Measure.restrict_restrict (measurable_fst f)] at a₀

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

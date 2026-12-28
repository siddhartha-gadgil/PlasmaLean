/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridWindows

/-! # Conditional compensation under arbitrary bounded observations of the past -/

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

variable {w : (ℕ → State) → ℝ} {C : ℝ}
namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Bounded information available at the earlier time multiplies the
compensated reward without changing its expected increment. -/
theorem weighted (g : u ∈ tests y i) (h : n ≤ m) (a : Measurable[observations n] w)
    (b : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w z * compensated L u m z ∂H) =
      ∫ z, w z * compensated L u n z ∂H := by
  have := p.finite
  have k := p.martingale g
  have j : Integrable (w * compensated L u m) H :=
    (k.integrable m).bdd_mul (a.mono (observations.le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ b)
  have l := condExp_mul_of_stronglyMeasurable_left a.stronglyMeasurable j (k.integrable m)
  have v : w * H[compensated L u m | observations n] =ᵐ[H] w * compensated L u n :=
    Filter.EventuallyEq.rfl.mul (k.condExp_ae_eq h)
  exact (integral_condExp (observations.le n) (f:=w * compensated L u m) (μ:=H)).symm.trans
    (integral_congr_ae (l.trans v))

/-- The joint occupation integrates the full history multiplier against
the exact conditional generator prediction. -/
theorem mark_weight (g : u ∈ tests y i) (m : ℕ) (a : Measurable w) (b : ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun z => w z.1 * u.2.1 z.2) (mark H L m) ∧
    (∫ z, w z.1 * u.2.1 z.2 ∂mark H L m) = ∫ z, w z * prediction L u.2.1 m z ∂H := by
  have := p.finite
  have := (p.step m).occupation
  have h := ((p.step m).tests_reg _ g).2.2
  rw [← p.mark_second m] at h
  have j : Integrable (fun z => w z.1 * u.2.1 z.2) (mark H L m) :=
    (h.comp_measurable measurable_snd).bdd_mul
      (a.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => b z.1)
  refine ⟨j,?_⟩
  rw [mark,Measure.integral_compProd j]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_const_mul]
  rfl

/-- Integrating the indexed occupation between any two grid times gives
the corresponding difference of expected cumulative compensation. -/
theorem between_accrued (g : u ∈ tests y i) (h : n ≤ m) (a : Measurable w)
    (b : ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun z => w z.1 * u.2.1 z.2) (between H L n m) ∧
    (∫ z, w z.1 * u.2.1 z.2 ∂between H L n m) =
      (∫ z, w z * accrued L u m z ∂H) - ∫ z, w z * accrued L u n z ∂H := by
  induction m, h using Nat.le_induction with
  | base => simp [between]
  | succ m h e =>
    rw [between_succ _ _ h]
    obtain ⟨j,k⟩ := p.mark_weight g m a b
    refine ⟨e.1.add_measure j,?_⟩
    rw [integral_add_measure e.1 j,e.2,k]
    simp only [accrued,mul_add]
    rw [integral_add ((p.accrued_int g m).bdd_mul a.aestronglyMeasurable (ae_of_all _ b))
      ((p.drift_int g m).bdd_mul a.aestronglyMeasurable (ae_of_all _ b))]
    ring

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

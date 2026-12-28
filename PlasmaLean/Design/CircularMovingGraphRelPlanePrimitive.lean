/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneTail

/-! # Compact primitives of zero-mean tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Offset

variable {g f : ℝ → ℝ} {a b w : ℝ}


theorem primitive (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : ∀ x ∉ Icc (-w) w, g x = 0) (z : (∫ x, g x) = 0) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      tsupport p ⊆ Icc (-w) w ∧ deriv p = g := by
  have i : Integrable g := c.continuous.integrable_of_hasCompactSupport k
  let p (x : ℝ) := ∫ y in Iic x, g y
  have d (x : ℝ) : HasDerivAt p (g x) x := by
    have e : p = fun x => (∫ y in (0:ℝ)..x, g y) + p 0 := by
      funext x
      apply sub_eq_iff_eq_add.mp
      exact intervalIntegral.integral_Iic_sub_Iic i.integrableOn i.integrableOn
    rw [e]
    apply HasDerivAt.add_const
    exact intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable)
      c.continuous.stronglyMeasurable.stronglyMeasurableAtFilter c.continuous.continuousAt
  have a : deriv p = g := funext fun x => (d x).deriv
  have b : Function.support p ⊆ Icc (-w) w := by
    intro x hx
    by_contra u
    apply hx
    change (∫ y in Iic x, g y) = 0
    by_cases h : x < -w
    · apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      exact s _ (fun e => h.not_ge (e.1.trans hy))
    have m : w < x := lt_of_not_ge (fun l => u ⟨not_lt.mp h,l⟩)
    have t := integral_add_compl (measurableSet_Iic (a:=x)) i
    have l : (∫ y in (Iic x)ᶜ, g y) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with y hy
      exact s _ (fun e => hy (e.2.trans m.le))
    rwa [z,l,add_zero] at t
  refine ⟨p,contDiff_infty_iff_deriv.mpr ⟨fun x => (d x).differentiableAt,by rwa [a]⟩,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc b,closure_minimal b isClosed_Icc,a⟩

end Offset

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

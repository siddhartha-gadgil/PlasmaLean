/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneConstant

/-! # The continuous flux with a specified spatial derivative -/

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


theorem recover (p : 0 < w) (i : Integrable f) (j : Integrable g)
    (gauss : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k →
      tsupport k ⊆ Icc (-w) w → (∫ x, deriv k x * f x) = -∫ x, k x * g x) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ᵐ x ∂volume.restrict (Ioo (-w) w), F x = f x) ∧
      ∀ a b, F b - F a = ∫ s in a..b, g s := by
  have l : LocallyIntegrable (tail g) volume := (tail_continuous j).locallyIntegrable
  obtain ⟨C,e⟩ := constant p (i.locallyIntegrable.sub l) (by
    intro k ck pk s
    have c := ck.continuous_deriv (by simp)
    have a : Integrable (fun x => deriv k x * f x) :=
      i.locallyIntegrable.integrable_smul_left_of_hasCompactSupport c pk.deriv
    have b : Integrable (fun x => deriv k x * tail g x) :=
      l.integrable_smul_left_of_hasCompactSupport c pk.deriv
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub a b,gauss k ck pk s,tail_derivative j ck pk,sub_self])
  refine ⟨fun x => C + tail g x,continuous_const.add (tail_continuous j),?_,?_⟩
  · filter_upwards [e] with s a
    exact (sub_eq_iff_eq_add.mp a).symm
  intro a b
  rw [add_sub_add_left_eq_sub,tail_difference j]

end Offset

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

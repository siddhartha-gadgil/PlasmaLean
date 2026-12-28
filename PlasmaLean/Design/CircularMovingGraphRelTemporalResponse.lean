/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTemporalMemory

/-! # Exponential response to a measurable input -/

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

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}



def filtered (I : ℝ → ℝ) (a t u : ℝ) := ∫ s in t..u, memory a u s * I s

theorem filtered_eq (I : ℝ → ℝ) (a t : ℝ) :
    filtered I a t = (fun x => Real.exp (-a*x)) *
      (fun x => ∫ s in t..x, (a*Real.exp (a*s)) * I s) := by
  ext x
  rw [Pi.mul_apply,filtered,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [memory,show a*(s-x) = -a*x + a*s by ring,Real.exp_add]
  ring

/-- The convolution solves the relaxation equation with zero initial reading. -/
structure Response (I : ℝ → ℝ) (a t u : ℝ) (y : ℝ → ℝ) : Prop where
  initial : y t = 0
  regular : AbsolutelyContinuousOnInterval y t u
  linear : ∀ᵐ x : ℝ, x ∈ uIcc t u → HasDerivAt y (a*(I x-y x)) x

theorem response {I : ℝ → ℝ} (h : IntervalIntegrable I volume t u) (a : ℝ) :
    Response I a t u (filtered I a t) := by
  have k : IntervalIntegrable (fun s => (a*Real.exp (a*s))*I s) volume t u :=
    h.continuousOn_mul (by fun_prop)
  have e : ContDiffOn ℝ 1 (fun x => Real.exp (-a*x)) (uIcc t u) := by fun_prop
  have b := k.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  refine ⟨by simp [filtered],?_,?_⟩
  · rw [filtered_eq]
    exact e.absolutelyContinuousOnInterval.mul b
  rw [filtered_eq]
  filter_upwards [k.ae_hasDerivAt_integral] with x m hx
  have y : HasDerivAt (fun y => Real.exp (-a*y)) (Real.exp (-a*x)*(-a)) x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul (-a)).exp
  have z := y.mul (m hx t left_mem_uIcc)
  apply z.congr_deriv
  have n : Real.exp (-a*x) * Real.exp (a*x) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  simp only [Pi.mul_apply]
  linear_combination a * I x * n


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

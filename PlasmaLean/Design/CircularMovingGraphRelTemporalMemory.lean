/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTemporalWindow

/-! # Response speed and the weight of a detector -/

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



/-- A bound on the gain of a detector with a signed input.
For nonnegative rising weights this is exactly their value at shutoff. -/
def cost (w : ℝ → ℝ) (t u : ℝ) := |w t| + ∫ s in t..u, |deriv w s|

theorem cost_rising {w : ℝ → ℝ} (a : AbsolutelyContinuousOnInterval w t u)
    (p : 0 ≤ w t) (k : ∀ s ∈ uIcc t u, 0 ≤ deriv w s) : cost w t u = w u := by
  have h : (∫ s in t..u, |deriv w s|) = ∫ s in t..u, deriv w s :=
    intervalIntegral.integral_congr (fun s m => abs_of_nonneg (k s m))
  rw [cost,h,a.integral_deriv_eq_sub,abs_of_nonneg p]
  ring

def memory (a u s : ℝ) := a * Real.exp (a*(s-u))

theorem memory_ac (a t u : ℝ) : AbsolutelyContinuousOnInterval (memory a u) t u := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  unfold memory
  fun_prop

theorem memory_derivative (a u s : ℝ) :
    HasDerivAt (memory a u) (a * memory a u s) s := by
  have h := ((((hasDerivAt_id' s).sub_const u).const_mul a).exp).const_mul a
  simpa only [memory, mul_one, mul_comm (Real.exp _) a] using! h

theorem memory_cost {a : ℝ} (h : 0 ≤ a) (t u : ℝ) : cost (memory a u) t u = a := by
  have z (s : ℝ) : 0 ≤ memory a u s := mul_nonneg h (Real.exp_pos _).le
  rw [cost_rising (memory_ac a t u) (z t) (fun s _ => by
    rw [(memory_derivative a u s).deriv]
    exact mul_nonneg h (z s))]
  simp [memory]

theorem average_cost (t u : ℝ) (l : t < u) :
    cost (fun _ => (u-t)⁻¹) t u = (u-t)⁻¹ := by
  simp [cost, abs_of_pos (sub_pos.mpr l)]


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

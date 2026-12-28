/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionThreshold

/-! # A time window estimate from the oscillation of electric displacement -/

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



variable {F w : ℝ → ℝ} {d : ℝ}

/-- Integrate by parts with displacement measured from the right endpoint.
This avoids a factor of two on a nonnegative increasing response. -/
theorem window_parts (f : AbsolutelyContinuousOnInterval F t u)
    (a : AbsolutelyContinuousOnInterval w t u) :
    (∫ s in t..u, w s * (-deriv F s)) =
      w t * (F t - F u) + ∫ s in t..u, deriv w s * (F s - F u) := by
  let g := fun s => F s - F u
  have c : ContDiffOn ℝ 1 (fun _ : ℝ => F u) (uIcc t u) := contDiffOn_const
  have b : AbsolutelyContinuousOnInterval g t u := f.sub c.absolutelyContinuousOnInterval
  have e : (∫ s in t..u, deriv w s * g s) - (∫ s in t..u, w s * (-deriv F s)) =
      w u * g u - w t * g t := by
    have j : IntervalIntegrable (fun s => -deriv F s) volume t u := f.intervalIntegrable_deriv.neg
    rw [← intervalIntegral.integral_sub (a.intervalIntegrable_deriv.mul_continuousOn b.continuousOn)
      (j.continuousOn_mul a.continuousOn)]
    change _ = (w * g) u - (w * g) t
    rw [← (a.mul b).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [a.ae_differentiableAt,b.ae_differentiableAt] with s m n hs
    rw [deriv_mul (m (uIoc_subset_uIcc hs)) (n (uIoc_subset_uIcc hs))]
    simp only [g,deriv_sub_const,mul_neg,sub_neg_eq_add]
  have q : g u = 0 := sub_self _
  rw [q,mul_zero] at e
  change _ = w t * g t + ∫ s in t..u, deriv w s * g s
  linarith only [e]

theorem window_bound (f : AbsolutelyContinuousOnInterval F t u)
    (a : AbsolutelyContinuousOnInterval w t u) (le : t ≤ u)
    (o : ∀ s ∈ Icc t u, |F s - F u| ≤ d) :
    |∫ s in t..u, w s * (-deriv F s)| ≤ (|w t| + ∫ s in t..u, |deriv w s|) * d := by
  rw [window_parts f a,add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (o t (left_mem_Icc.mpr le)) (abs_nonneg _)
  rw [← Real.norm_eq_abs,← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.norm_integral_le_integral_norm le).trans
    (intervalIntegral.integral_mono_on le
      (a.intervalIntegrable_deriv.mul_continuousOn
        (f.continuousOn.sub continuousOn_const)).norm (a.intervalIntegrable_deriv.abs.mul_const d) ?_)
  intro s m
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (o s m) (abs_nonneg _)


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

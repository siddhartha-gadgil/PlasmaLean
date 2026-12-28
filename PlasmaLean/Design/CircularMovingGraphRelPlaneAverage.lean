/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneVariation

/-! # Compare the exact plane reading with a finite detector -/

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

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


variable {w z q : ℝ}

theorem trace_near_mean (pw : 0 < w) (a : RegularFlux r w t) (y : z ∈ Ioo (-w) w) :
    |sharpFlux r t z - electricReading r 0 w t| ≤
      ∫ s in Ioo (-w) w, ‖chargeShift r t s‖ := by
  obtain ⟨F,c,e,b⟩ := a.extension
  have k : electricReading r 0 w t = Offset.mean F 0 w := by
    rw [electricReading,strip_origin,Offset.mean,zero_sub,zero_add,integral_congr_ae e]
  rw [sharpFlux,(Offset.limit c y e).limUnder_eq,k,abs_sub_comm]
  apply Offset.mean_near c pw
  intro x hx
  rw [zero_sub,zero_add] at hx
  have l : uIoc z x ⊆ Ioo (-w) w := by
    intro u hu
    exact ⟨lt_trans (lt_min y.1 hx.1) hu.1,
      lt_of_le_of_lt hu.2 (max_lt y.2 hx.2)⟩
  rw [b,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set (shift_int r t).norm.integrableOn
      (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall fun _ h => l h))

theorem sharp_uniform (a : ∀ t ∈ Icc (0:ℝ) 10, RegularFlux r SI.light t)
    (c : Detector r 0 SI.light q)
    (b : ∀ t ∈ Icc (0:ℝ) 10,
      (∫ z in Ioo (-SI.light) SI.light, ‖chargeShift r t z‖) < 4*q)
    (y : z ∈ Ioo (-SI.light) SI.light) (ht : t ∈ Icc 0 10)
    {u : ℝ} (hu : u ∈ Icc 0 10) :
    |sharpFlux r t z - sharpFlux r u z| < 18*q := by
  have m := (trace_near_mean r light_pos (a _ ht) y).trans_lt (b _ ht)
  have n := (trace_near_mean r light_pos (a _ hu) y).trans_lt (b _ hu)
  have p : 0 ≤ q := by linarith [abs_nonneg (sharpFlux r t z - electricReading r 0 SI.light t)]
  have h : |u-t| ≤ 10 := abs_le.mpr
    ⟨by linarith [hu.1,ht.2],by linarith [ht.1,hu.2]⟩
  have k := (c.variation t ht u hu).trans (mul_le_mul_of_nonneg_left h p)
  rw [abs_lt] at m n ⊢
  rw [abs_le] at k
  constructor <;> linarith

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

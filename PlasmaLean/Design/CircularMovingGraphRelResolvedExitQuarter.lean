/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSample

/-! # The one-way quarter coefficient for radial positive variation in the isotropic phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Crossing
variable {n : ℕ} {t : ℝ} {i : Fin 4} {T : Set ℝ}

theorem one_quarter (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4) (V : Space) :
    (∫ p, max ⟪SI.speed i p,V⟫ 0 ∂Gross.phase x i t) =
      ‖V‖ * (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4) := by
  have q := IsotropicFlux.mean_projection x ht i (φ:=fun _ => 1)
    continuous_const (fun _ _ => rfl) V
  simp only [IsotropicFlux.projected,abs_one,one_mul] at q
  have f : Continuous (fun p => ⟪SI.speed i p,V⟫) :=
    (SI.speed_smooth i).continuous.inner continuous_const
  have e := oneWay_equal (x:=x) ht i (φ:=fun _ => 1) (fun _ => rfl) 1 V
  simp only [oneWay,abs_one,one_mul,neg_one_mul] at e
  have u := phase_integrable (x:=x) ht i (f.max (continuous_const (y:=0)))
  have j := phase_integrable (x:=x) ht i (f.neg.max (continuous_const (y:=0)))
  have h := integral_add u j
  simp only [Pi.neg_apply,max_zero_add_max_neg_zero_eq_abs_self] at h
  linarith only [h,q,e]

theorem expected_charge (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4)
    (U : Space) (ρ : ℝ) (n : ℕ) (z : Space) :
    (∫⁻ p, charge i U ρ n (t,z,p) ∂Gross.phase x i t) =
      ENNReal.ofReal (radial ρ n ‖z-U‖ *
        (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4)) := by
  have m : Continuous (fun p => cost U ρ n z (SI.speed i p)) :=
    (continuous_const (y:=slope ρ n ‖z-U‖)).mul
      (((SI.speed_smooth i).continuous.inner (𝕜:=ℝ) (continuous_const (y:=z-U))).max continuous_const)
  have j := phase_integrable (x:=x) ht i m
  have l := ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun p => cost_nonneg U ρ n z (SI.speed i p))
  simp only [Crossing.charge]
  rw [← l]
  simp only [cost,integral_const_mul,one_quarter x ht i,radial,mul_assoc]

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

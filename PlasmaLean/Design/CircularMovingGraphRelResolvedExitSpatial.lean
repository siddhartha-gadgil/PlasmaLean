/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitQuarter

/-! # The counting intensity of every inner approximation is bounded by the physical outward flux -/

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

theorem moment_nn (i : Fin 4) (μ : Measure Space) :
    0 ≤ IsotropicFlux.moment i (fun _ => 1) μ :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem charge_off {t : ℝ} {z : Space} (p : 0 < ρ) (j : z ∉ ball U ρ) :
    ∀ q : Space, charge i U ρ n (t,z,q) = 0 := by
  rw [mem_ball,dist_eq_norm] at j
  intro q
  simp [charge,cost,slope_zero p.le (le_of_not_gt j)]

theorem radial_cost (U : Space) (p : 0 < ρ) (n : ℕ) {m : ℝ} (k : 0 ≤ m) :
    (∫⁻ z : Space, ENNReal.ofReal (radial ρ n ‖z-U‖ * m)) ≤
      ENNReal.ofReal (4*Real.pi*ρ^2*m) := by
  have c : Continuous (fun z : Space => radial ρ n ‖z-U‖ * m) :=
    ((radial_cont ρ n).comp (continuous_id.sub continuous_const).norm).mul continuous_const
  have a : HasCompactSupport (fun z : Space => radial ρ n ‖z-U‖ * m) := by
    apply HasCompactSupport.intro (isCompact_closedBall U ρ)
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [radial_zero p.le (le_of_not_ge hz),zero_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport a)
    (ae_of_all _ fun z => mul_nonneg (radial_nonneg _ _ (norm_nonneg _)) k),
    integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (shell_mass U p n) k)

end Crossing

namespace Measurement
open Crossing
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem instantaneous_bound {t : ℝ} (ht : t ∈ I) (p : 0 < ρ)
    (q : ball U ρ ⊆ protectedSI v W w Λ) (D : Set Space) (i : Fin 4) (n : ℕ) :
    (∫⁻ s, charge i U ρ n s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      ENNReal.ofReal (4*Real.pi*ρ^2 *
        (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4)) := by
  rw [Crossing.snapshot _ _ _ _ charge_meas]
  refine le_trans ?_ (radial_cost U p n (div_nonneg (moment_nn _ _) (by norm_num)))
  refine lintegral_mono' Measure.restrict_le_self ?_
  intro z
  dsimp only
  by_cases j : z ∈ ball U ρ
  · rw [r.phase_quiet h ht (q j) i,expected_charge x ht]
  simp only [charge_off p j,lintegral_zero,zero_le]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRateTail

/-! # The angular current tail in Maxwell norm -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Wave.Release
open Onset Onset.Relaxation WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
variable {t s C H : ℝ} {Y : ℝ → RelJump.Square}

open Angular

def layerCost (_d : Loaded b W S w Λ) :=
  2 * (Angular.size (Angular.envelope x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) *
    Real.sqrt (flowCost (charges (chargeUnit ε)) b.Rₘ))

theorem layerCost_nonneg (d : Loaded b W S w Λ) : 0 ≤ layerCost d :=
  mul_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))

theorem tail_pair (d : Loaded b W S w Λ) (ht : 0 ≤ t)
    (hu : 0 < η) (a : ∀ i, 0 ≤ α i)
    (p : ∀ i, i ≠ 5 → b.Rₘ ^ 3 / η ^ 2 ≤ α i) :
    ‖Relaxation.deficit d.profile.data α t - entry d‖ ≤
      Real.exp (-(η ^ 2)⁻¹ * t) * layerCost d := by
  have g (i : Fin 6) (j : i ≠ 5) := tail_cost d.profile.data i (a i) ht
    (by positivity : 0 ≤ (η ^ 2)⁻¹) (by rw [← div_eq_mul_inv]; exact p i j)
  rw [← launch_current d,Relaxation.deficit,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (g 0 (by norm_num)) (g 2 (by norm_num))).trans_eq
    (by unfold layerCost; ring))

theorem integral_tail {B : ℝ} (h : 0 < η) (p : 0 ≤ B) :
    (∫ s in (0:ℝ)..t, Real.exp (-(η ^ 2)⁻¹ * s) * B) ≤ η ^ 2 * B := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left Real.exp
    (by exact neg_ne_zero.mpr (by positivity : (η ^ 2)⁻¹ ≠ 0)),integral_exp,
    mul_zero,Real.exp_zero,smul_eq_mul,inv_neg,inv_inv]
  have u := mul_nonneg (sq_nonneg η) (Real.exp_pos (-(η ^ 2)⁻¹ * t)).le
  exact mul_le_mul_of_nonneg_right (by linarith only [u]) p

theorem total_layer (d : Loaded b W S w Λ) (ht : 0 < t)
    (hu : 0 < η) (a : ∀ i, 0 ≤ α i)
    (p : ∀ i, i ≠ 5 → b.Rₘ ^ 3 / η ^ 2 ≤ α i) :
    ‖t • (Relaxation.profile d.profile.data (α 0 * t) (α 2 * t) - entry d)‖ ≤
      η ^ 2 * layerCost d := by
  have j : IntervalIntegrable (Relaxation.deficit d.profile.data α) volume 0 t :=
    (Relaxation.interval d.profile.data 0 (a 0) ht.le).add
      (Relaxation.interval d.profile.data 2 (a 2) ht.le)
  have k : (∫ _ in (0:ℝ)..t, entry d) = t • entry d := by
    rw [intervalIntegral.integral_const, sub_zero]
  rw [Relaxation.profile_scaled d.profile.data ht a,smul_sub,smul_inv_smul₀ ht.ne',
    ← k,← intervalIntegral.integral_sub j intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans
    (le_trans ?_ (integral_tail hu (t:=t) (layerCost_nonneg d)))
  apply intervalIntegral.integral_mono_on ht.le (j.sub intervalIntegrable_const).norm
    (Continuous.intervalIntegrable (by fun_prop) ..)
  exact fun _ i => tail_pair d i.1 hu a p

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

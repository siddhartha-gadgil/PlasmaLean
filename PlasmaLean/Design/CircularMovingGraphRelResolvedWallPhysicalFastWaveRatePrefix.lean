/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRateDelayed

/-! # Quantitative Duhamel estimate on every prefix -/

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

theorem current_prefix (r : Physical d L hi α K) {B : ℝ}
    (j : 0 < η) (h : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 10), ‖r.evolution.J t‖ ≤
      B * η + Real.exp (-(η ^ 2)⁻¹ * t) * layerCost d) (i : t ∈ Icc (0 : ℝ) 10) :
    (∫ s in (0 : ℝ)..t, ‖r.evolution.J s‖) ≤
      t * (B * η) + η ^ 2 * layerCost d := by
  let g (s : ℝ) := Real.exp (-(η ^ 2)⁻¹ * s) * layerCost d
  have p : Continuous g := by unfold g; fun_prop
  have q : IntervalIntegrable g volume 0 t := p.intervalIntegrable ..
  have k := r.evolution.whole.timeInt.norm.intervalIntegrable (a:=0) (b:=t)
  have u : IntervalIntegrable (fun s => B * η + g s) volume 0 t := intervalIntegrable_const.add q
  have v : (∫ s in (0 : ℝ)..t, ‖r.evolution.J s‖) ≤ ∫ s in (0 : ℝ)..t, B * η + g s := by
    rw [intervalIntegral.integral_of_le i.1,intervalIntegral.integral_of_le i.1]
    exact integral_mono_ae k.1 u.1
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right i.2) h)
  rw [intervalIntegral.integral_add intervalIntegrable_const q,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at v
  exact v.trans (add_le_add le_rfl (integral_tail j (layerCost_nonneg d)))

theorem forced_prefix (r : Physical d L hi α K) (i : t ∈ Icc (0 : ℝ) 10) :
    ‖actual r t - freeState d t‖ ≤ ∫ s in (0 : ℝ)..t, ‖r.evolution.J s‖ := by
  rw [actual,freeState,forced,← map_sub,(MaxwellGroup.free t).norm_map,interaction,
    add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_integral_norm i.1).trans ?_
  simp only [LinearIsometry.norm_map,norm_neg,le_refl]

theorem layer_rate {B : ℝ}
    (p : 0 < η) (i : t ∈ Icc (0 : ℝ) 10) (v : η ≤ t)
    (a : ∀ i, 0 ≤ α i) (u : ∀ i, i ≠ 5 → b.Rₘ ^ 3 / η ^ 2 ≤ α i)
    (r : Physical d L hi α K) (k : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 10), ‖r.evolution.J t‖ ≤
      B * η + Real.exp (-(η ^ 2)⁻¹ * t) * layerCost d) :
    ‖actual r t - composite d α t‖ ≤ (B + 2 * layerCost d) * t * η := by
  have b₀ := (forced_prefix r i).trans (current_prefix r p k i)
  have b₁ := total_layer d (p.trans_le v) p a u
  rw [composite,← sub_sub]
  refine (norm_sub_le ..).trans ((add_le_add b₀ b₁).trans ?_)
  have z := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v p.le) (layerCost_nonneg d)
  linarith only [z]

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

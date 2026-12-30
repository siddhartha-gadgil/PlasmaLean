/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupLocal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedPulse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTraces
public import PlasmaLean.Design.CircularMovingGraphRelEveryInitial
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCosts

/-! # Actual moments of a smooth matched pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse

variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {θ : Mollifier.Traces v} {J : Gaps θ}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10}
    {d : BalancedPulse b W S w Λ L F hi rate} {u : ℝ → Space → Cell}

theorem readings (tr : d.evolution.Traced u) :
    ∀ᵐ z, Reading (u 0 z) := by
  filter_upwards [Every.launch_eq tr,
      RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
      Measure.ae_ae_of_ae_prod d.profile.data.law] with z k j h
  apply point d.profile d.width z
  rw [k]
  exact EventuallyEq.trans j h

theorem moment_int (tr : d.evolution.Traced u) (i : Fin 6)
    {a : Space → ℝ} (c : ContDiff ℝ ∞ a) :
    Integrable (fun z => ∫ p, u 0 z (i,p) * a p) := by
  let b : ContDiffBump (0:Space) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let d : Every.Sensor := ⟨i,fun p => b p * a p,b.contDiff.mul c,
    b.hasCompactSupport.mul_right⟩
  apply (Every.read_int tr d 0).congr
  filter_upwards with z
  rw [Every.Sensor.read_eq]
  apply integral_congr_ae
  filter_upwards [species_ae (tr.support 0 z) i] with p h
  change (b p*a p) • u 0 z (i,p) = _
  by_cases y : p ∈ closedBall (0:Space) L
  · rw [b.one_of_mem_closedBall (closedBall_subset_closedBall
      (show L ≤ |L|+1 by linarith [le_abs_self L]) y),one_mul,smul_eq_mul,mul_comm]
  rw [h y,smul_zero,zero_mul]

theorem count_int (tr : d.evolution.Traced u) (i : Fin 6) :
    Integrable (fun z => rawCount (u 0 z) i) := by
  simpa only [rawCount,mul_one] using moment_int tr i (contDiff_const (c:=(1:ℝ)))

theorem heat_int (tr : d.evolution.Traced u) :
    Integrable (fun z => cellHeat (u 0 z)) := by
  apply integrable_finsetSum
  exact fun i _ => moment_int tr i.castSucc.castSucc (shellK_smooth (masses_pos i.castSucc.castSucc))

theorem total_int (tr : d.evolution.Traced u) :
    Integrable (fun z => totalHeat (u 0 z)) := by
  apply integrable_finsetSum
  exact fun i _ => moment_int tr i (shellK_smooth (masses_pos i))

theorem nonneg (tr : d.evolution.Traced u) (z : Space) : 0 ≤ cellHeat (u 0 z) := by
  apply Finset.sum_nonneg
  intro i _
  apply integral_nonneg_of_ae
  filter_upwards [species_ae (tr.box 0 z) i.castSucc.castSucc] with p h
  exact mul_nonneg h.1 (shellK_nonneg _ _)

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatExact

/-! # Pointwise magnitude of field work from the measured phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)
theorem phase_bound (t : ℝ) (z : Space) : ‖phase r t z‖ ≤ phaseCap b.P b.N L := by
  have h := r.traces.box t (Spatial.back z)
  have b := integralTest_bound (φ := fun _ => (1:ℝ)) h
    (r.traces.support t (Spatial.back z)) (C := 1) (fun _ _ => by simp)
  have e : ‖phase r t z‖ = integralTest (fun _ => 1) (phase r t z) := by
    rw [L1.norm_eq_integral_norm,integralTest]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [mul_one]
    exact Real.norm_of_nonneg hp.1
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [mul_one,Real.norm_eq_abs] at b
  exact b

theorem flux_bound (i : Fin 4) (t : ℝ) (z : Space) :
    ‖r.system.flux i t z‖ ≤ fluxCeiling b.P b.N L := by
  refine (Gross.Cone.number_speed r.system i t z).trans
    (mul_le_mul_of_nonneg_left ?_ light_pos.le)
  rw [Operation.number r.thermal]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 10^20)
  unfold rawCount
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    ((Window.species_norm i.castSucc.castSucc (phase r t z)).trans (phase_bound r t z)))

theorem work_bound {E : ℝ} {z : Space} (e : ‖r.system.E t z‖ ≤ E) :
    ‖work r t z‖ ≤ workCeiling b.P b.N L E := by
  have j (i : Fin 4) :
      ‖r.system.work i t z‖ ≤ ‖SI.charge i‖ * (|E| * fluxCeiling b.P b.N L) := by
    rw [SI.System.work,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (e.trans (le_abs_self _)) (flux_bound r i t z) (norm_nonneg _) (abs_nonneg _))
  unfold workCeiling
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (j 2) (j 3))

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

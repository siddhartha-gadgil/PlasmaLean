/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatWork

/-! # Measured electron and ash energy decrease, including SI work -/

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

theorem work_balance (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    Withdrawal.scale * decrease r t =
      Withdrawal.scale * (cumulative r.cells (Operation.extracted v.a.p b.P) univ t +
        cumulative r.cells (Operation.radiation v.a.p) univ t -
        cumulative r.cells (Operation.deposit v.a.p) univ t) - electricalWork r t := by
  have j {f : ℝ → ℝ} (i : IntegrableOn f Retain.I) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (i.mono_set (Icc_subset_Icc_right ht.2))
  have q := (Operation.cells_of_traces b.box r.traces).nonneg
  have a := j (rateSum_int d r.traces (Operation.deposit_meter v.a.p q))
  have y := j (rateSum_int d r.traces (Operation.radiation_meter v.a.p q))
  have c := j (rateSum_int d r.traces (Operation.extracted_meter v.a.p q))
  have e : electricalWork r t =
      ∫ u in (0:ℝ)..t, supplied r u - Withdrawal.scale * reaction r u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun _ m => work_rate r h (Icc_subset_Icc_right ht.2 m)
  have i : IntervalIntegrable (reaction r) volume 0 t := (a.sub y).sub c
  rw [chamber r h ht,e,intervalIntegral.integral_sub
    (j (supply_int r)) (i.const_mul Withdrawal.scale),intervalIntegral.integral_const_mul]
  unfold reaction
  erw [intervalIntegral.integral_sub (a.sub y) c,intervalIntegral.integral_sub a y]
  simp only [cumulative,setIntegral_univ,rateSum]
  ring

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

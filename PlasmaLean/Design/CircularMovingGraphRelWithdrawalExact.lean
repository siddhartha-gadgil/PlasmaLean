/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalElectric

/-! # Exact work and extraction law on an observed physical vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

/-- Integrated SI work on the two populations, in joules. -/
def electricalWork (t : ℝ) := ∫ u in (0:ℝ)..t, workRate r u

theorem work_balance (pl : 0 < Λ) (sep : WallSeparated d.v d.W Λ) (ht : t ∈ Retain.I) :
    scale * carrierChange r (vessel d (SI.light*Λ)) t =
      scale * (total r (Operation.extracted d.a.p P) t + total r (Operation.radiation d.a.p) t -
        total r (Operation.deposit d.a.p) t) - electricalWork r t := by
  have j {f : ℝ → ℝ} (i : IntegrableOn f Retain.I) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (i.mono_set (Icc_subset_Icc_right ht.2))
  have q := (Distributed.cells r).nonneg
  have a := j (reading_integrable r pl (Operation.deposit_meter d.a.p q))
  have b := j (reading_integrable r pl (Operation.radiation_meter d.a.p q))
  have c := j (reading_integrable r pl (Operation.extracted_meter d.a.p q))
  have e : electricalWork r t =
      ∫ u in (0:ℝ)..t, inputRate r u - scale * reaction r u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun _ h => work_rate r pl (Icc_subset_Icc_right ht.2 h)
  have i : IntervalIntegrable (reaction r) volume 0 t := (a.sub b).sub c
  rw [chamber_balance r pl sep ht,e,intervalIntegral.integral_sub
    (j (input_int r pl)) (i.const_mul scale),intervalIntegral.integral_const_mul]
  unfold reaction
  erw [intervalIntegral.integral_sub (a.sub b) c,intervalIntegral.integral_sub a b]
  unfold total cumulative inputRate reading MeteredRun.phase
  ring

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

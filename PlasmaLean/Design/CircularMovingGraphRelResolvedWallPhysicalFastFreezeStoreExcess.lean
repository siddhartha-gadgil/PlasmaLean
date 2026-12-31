/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreAverage

/-! # A three-quarter second conversion credit on the excess bill -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Inventory

theorem release_constant : Real.exp (3*0.75) ≤ 9.75 := by
  refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (n:=4) (by norm_num)).mp ?_
  rw [← Real.exp_natCast_mul, show (↑(4:ℕ) : ℝ)*(3*0.75) = ↑(9:ℕ)*1 by norm_num,
    Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9).trans (by norm_num)

theorem released_excess {B X N : ℝ} (t u : ℝ) (n : 0 ≤ B) (k : B ≤ 3900*X)
    (m : 0 ≤ N) (w : B - 3500*X ≤ N) :
    released t u * B - 3500*X ≤ max 0 (released (t-0.75) u) * N := by
  have a : 0 ≤ retained t u := (Real.exp_pos _).le
  have j : Real.exp (3*0.75)*(B-3500*X) ≤ B := by
    rcases le_total (B-3500*X) 0 with b|b
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le b).trans n
    linarith only [mul_le_mul_of_nonneg_right release_constant b,k]
  rcases le_total (B-3500*X) 0 with z|z
  · refine le_trans ?_ (mul_nonneg (le_max_left ..) m)
    rw [released]
    linarith only [z,mul_nonneg a n]
  refine le_trans ?_ (mul_le_mul (le_max_right ..) w z (le_max_left ..))
  have e : retained (t-0.75) u = retained t u * Real.exp (3*0.75) := by
    rw [retained,retained,← Real.exp_add]
    congr 1
    ring
  rw [released,released,e]
  linarith only [mul_le_mul_of_nonneg_left j a]

theorem birth_ceiling (r : Physical d L hi α K) (A : Set Space) (u : ℝ) :
    birth r A u ≤ 3900 * Stability.count v.a.p b.P r.cells A u := by
  have g := Operation.produced_meter (P:=b.P) (L:=L) v.a.p b.box
  have j := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  rw [Stability.count,← integral_const_mul]
  exact integral_mono (meter_space r g u).integrableOn
    ((meter_space r j u).integrableOn.const_mul 3900)
    (fun z => Inventory.price v.a.p (r.packed_cells.packed u z))

theorem drained_cost (r : Physical d L hi α K) (A : Set Space) {I O : ℝ}
    (p : t ∈ Icc (0:ℝ) 10) (i : 0 ≤ I) (o : 0 ≤ O)
    (a : ∀ u ∈ Icc (0:ℝ) t, birth r A u - 3500 * Stability.count v.a.p b.P r.cells A u ≤ I)
    (c : ∀ u ∈ Icc (0:ℝ) t, birth r A u ≤ O) :
    (∫ u in (0:ℝ)..t, drained r A t u) ≤ 30/31 * O * t ∧
    (∫ u in (0:ℝ)..t, drained r A t u) - 3500 * Stability.burn v.a.p b.P r.cells A t ≤
      4107/4600 * I * t := by
  have j := drained_int r A t p
  constructor
  · refine le_trans (cohort_average p (by norm_num : (0:ℝ) ∈ Icc 0 10) o j ?_) (by norm_num)
    intro u k
    rw [sub_zero]
    exact mul_le_mul (le_max_right ..) (c u k) (birth_nonneg r A u) (le_max_left ..)
  have g : IntervalIntegrable (Stability.count v.a.p b.P r.cells A) volume 0 t :=
    meter_interval r (Operation.events_meter v.a.p b.box) p A
  rw [Stability.burn,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub j (g.const_mul 3500)]
  refine le_trans (cohort_average p (by norm_num : (0.75:ℝ) ∈ Icc 0 10) i
    (j.sub (g.const_mul 3500)) ?_) (by norm_num)
  intro u k
  exact released_excess t u (birth_nonneg r A u) (birth_ceiling r A u) i (a u k)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

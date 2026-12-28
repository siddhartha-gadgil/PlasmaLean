/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroRecord
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticFamily

/-! # Gross emission on a fixed reference ball and the cost of small conduction -/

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


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

variable {ρ A t f₀ : ℝ}


/-- The reference ball is chosen independently of the ratio requested
for the conduction current. The average here is per initial electron. -/
theorem Record.gyro_ball (rec : d.Record p o draw E₀ B₀ Z F r)
    (u : MagneticBall d ρ Λ) (he : 0 < ε) (h : t ∈ Icc (0:ℝ) 10) :
    4.45 * (magneticUnit ε * (3*d.l/4))^2 <
      (∫ z in axisBall ρ Λ, gyroReading r.system t z) / volume.real (axisBall ρ Λ) := by
  have eq := ae_restrict_of_ae_restrict_of_subset u.quiet (rec.gyro_read h)
  rw [integral_congr_ae eq,integral_const_mul,lt_div_iff₀ u.volume_pos]
  have v := u.energy r he rec.protected_core.undisturbed t h
  have a := (Gyro.gross_bounds x.control h).1
  have nonneg := mul_nonneg u.volume_pos.le (sq_nonneg (magneticUnit ε * (3*d.l/4)))
  exact lt_of_eq_of_lt (by ring)
    ((mul_lt_mul_of_pos_left v (by norm_num : (0:ℝ) < 4.45)).trans_le
      (mul_le_mul_of_nonneg_right a (nonneg.trans v.le)))

/-- For the specified sufficient amplitude criterion the average gross
emission grows at least quadratically in the inverse tolerance. -/
theorem Record.gyro_cost (rec : d.Record p o draw E₀ B₀ Z F r)
    {κ : ℝ≥0} {η w : ℝ} (u : MagneticBall d ρ Λ)
    (pt : 0 < τ) (he : 0 < ε) (pη : 0 < η)
    (large : threshold τ ε η w ρ κ < d.l) (h : t ∈ Icc (0:ℝ) 10) :
    4.45 * ((3/2)*fieldCost τ ε ρ/η)^2 <
      (∫ z in axisBall ρ Λ, gyroReading r.system t z) / volume.real (axisBall ρ Λ) := by
  have e := fieldCost_lt d he pη u.radius large
  have a : (3/2)*fieldCost τ ε ρ/η < magneticUnit ε * (3*d.l/4) :=
    (div_lt_iff₀ pη).mpr (by linarith only [e])
  have g := fieldCost_pos pt he u.radius
  refine lt_trans ?_ (rec.gyro_ball u he h)
  gcongr

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

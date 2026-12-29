/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingSI
public import PlasmaLean.Design.CircularMovingGraphRelGyroWindow

/-! # Cyclotron escape thresholds for the actual loss switch -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Cooling

variable {a : Preparation} {c N t : ℝ} {P : Parameters} {z : Zone a c N}
    {p : Inventory z} {b : Calibrated} {u : Cell} {ℓ : ℝ}


/-- m is the escaping fraction times the square of the local field
in tesla. This is a bound on a specified loss, not an opacity law. -/
theorem cyclotron (p : Inventory z) (hc : P.c = c) (hq : P.q = 0.01)
    (h : t ∈ Icc (0:ℝ) 10) {m : ℝ} (j : m ∈ Icc 0 0.89) :
    Accepts a.p P (p.cell t) (unit * (N * (Gyro.gross z.control t * m))) := by
  have b := Gyro.gross_bounds z.control h
  have c := Gyro.cooling_floor z.control h
  have n : 0.9 ≤ N := z.control.density.1
  have g : 0 ≤ Gyro.gross z.control t := by linarith only [b.1]
  have n₀ : 0 < N := by linarith only [n]
  have v : 0 ≤ m := j.1
  apply accepts_margin p hc hq h (by have := unit_pos; positivity)
  have a := mul_le_mul b.2 j.2 j.1 (by norm_num)
  have w : 1.1115 < z.control.C t - Gyro.gross z.control t * m := by
    linarith only [a,c]
  rw [mul_div_cancel_left₀ _ unit_pos.ne',← mul_sub]
  nlinarith only [w,n]

/-- If the saturation requirement is dropped and only energy and sign
are imposed, the admissible range is larger. -/
theorem energy (z : Zone a c N) {m : ℝ → ℝ} (c₀ : ContinuousOn m (Icc 0 10))
    (s : ∀ t ∈ Icc (0:ℝ) 10, m t ∈ Icc 0 1.018) :
    Gyro.Split z (fun t => Gyro.gross z.control t * m t) ∧
    ∀ t ∈ Icc (0:ℝ) 10, 0.0043 < z.control.C t - Gyro.gross z.control t * m t := by
  have v (t : ℝ) (h : t ∈ Icc 0 10) :
      0.0043 < z.control.C t - Gyro.gross z.control t * m t := by
    have u := mul_le_mul (Gyro.gross_bounds z.control h).2 (s _ h).2 (s _ h).1 (by norm_num)
    linarith only [u,Gyro.cooling_floor z.control h]
  exact ⟨Gyro.rebook z ((Gyro.continuous_gross _).mul c₀)
    (fun t h => by linarith only [v t h]),v⟩

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

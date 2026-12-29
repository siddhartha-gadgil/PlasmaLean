/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseMedium

/-! # A residual bound for the endpoint-frozen source -/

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


namespace Brightness

open Bath.Burn.Rel.Einstein Grey
namespace Tint

open Bath

variable (c : Rel.Control) {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 2 ≤ F z)

variable {z y : Space}
include p

theorem mismatch (h : t ∈ Icc (0:ℝ) 10) (a : |F y - F z| ≤ N/21) :
    |source c N F t y - source c N F t z| ≤ N^2 := by
  have e : source c N F t y - source c N F t z =
      N * (F y - F z) * Hue.localTemp c t := by unfold source; ring
  have w := Hue.temp_bounds c h
  have r : 0 < Hue.localTemp c t := lt_trans (by norm_num) w.1
  rw [e,abs_mul,abs_mul,abs_of_pos p,abs_of_pos r]
  refine le_trans (b:=N*(N/21)*21) ?_ (by linarith)
  have := w.2.le
  gcongr

include lo

theorem slow (u : N ≤ 0.04) (h : t ∈ Icc (0:ℝ) 10) (a : |F y - F z| ≤ N/21) :
    |N*F z*Hue.derivative c t| ≤ (transfer c N cf).rate t y * (40*N^2) := by
  have pz : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  have e : F z ≤ 1.01 * F y := by linarith only [(abs_le.mp a).1,lo y,u]
  rw [abs_mul,abs_of_pos (mul_pos p pz),rate c cf N h]
  refine le_trans (mul_le_mul_of_nonneg_left (Hue.speed c h) (mul_pos p pz).le) ?_
  have j := mul_le_mul_of_nonneg_right (Hue.rate_bounds c h).1
    (le_trans (by norm_num) (lo y))
  field_simp
  linarith only [j,e,lo y]

theorem residual (u : N ≤ 0.04) (h : t ∈ Icc (0:ℝ) 10) (a : |F y - F z| ≤ N/21) :
    let m := transfer c N cf
    |m.emission t y - m.rate t y * source c N F t z - N*F z*Hue.derivative c t| ≤
      m.rate t y * (41*N^2) := by
  dsimp only
  rw [balance c cf p h y,← mul_sub]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (positive c cf p lo h y)]
  have b := mul_le_mul_of_nonneg_left (mismatch c p h a) (positive c cf p lo h y).le
  linarith only [b,slow c cf p lo u h a]


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

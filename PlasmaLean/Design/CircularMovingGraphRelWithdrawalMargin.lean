/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalReversal

/-! # Strict margins after perturbing all four channels and the launch count -/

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

/-- Initial electron count and the four cumulative readings may all
differ from their bulk predictions. Bounds are absolute at a given
pulse time and measured against the same reference mass. -/
theorem robust {a : Preparation} {c m n : ℝ}
    (x : Zone a c 1) (y : Zone a c 0.9) (p : 0 < m) (q : 0 ≤ n)
    {t U H E A B : ℝ} (h : t ∈ Ioc 0 10)
    (u : |U - (m+n)| ≤ 0.000001*(m+n))
    (hc : |H - (m*x.control.controllerOutput t + n*y.control.controllerOutput t)| ≤
      0.000001*(m+n)*t)
    (ev : |E - (m*x.s.burn t + n*y.s.burn t)| ≤ 0.000001*(m+n)*t)
    (ac : |A - (m*x.control.convertedEnergy t + n*y.control.convertedEnergy t)| ≤
      0.000001*(m+n)*t)
    (br : |B - (m*x.control.radiatedEnergy t + n*y.control.radiatedEnergy t)| ≤
      0.000001*(m+n)*t) :
    0 < U ∧ Lower U t H E A B ∧ 0.034*U*t < H+B-A := by
  have i := Ioc_subset_Icc_self h
  have r := mul_le_mul_of_nonneg_right (abs_le.mp u).2 h.1.le
  have l := mul_pos p h.1
  have k := mul_nonneg q h.1.le
  have u0 : 0 < U := by linarith only [p,q,(abs_le.mp u).1]
  have xn := x.net_cooling h
  have yn := y.net_cooling h
  rw [← x.control.carrier_balance i] at xn
  rw [← y.control.carrier_balance i] at yn
  have g : 0.034*U*t < H+B-A := by
    linarith only [r,l,k,(abs_le.mp hc).1,(abs_le.mp br).1,(abs_le.mp ac).2,
      mul_lt_mul_of_pos_left xn p,mul_le_mul_of_nonneg_left yn.le q]
  refine ⟨u0,⟨max_lt ?_ ?_,?_,?_⟩,g⟩
  · linarith only [r,l,k,(abs_le.mp hc).1,mul_lt_mul_of_pos_left (x.controller_amount h) p,
      mul_le_mul_of_nonneg_left (y.controller_amount h).le q]
  · linarith only [r,l,k,(abs_le.mp hc).1,(abs_le.mp ev).2,
      mul_lt_mul_of_pos_left (x.controller_events h) p,
      mul_le_mul_of_nonneg_left (y.controller_events h).le q]
  · linarith only [l,k,(abs_le.mp hc).1,(abs_le.mp ac).2,
      mul_lt_mul_of_pos_left (x.controller_share h) p,
      mul_le_mul_of_nonneg_left (y.controller_share h).le q]
  · linarith only [g,mul_pos u0 h.1]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMFirst

/-! # The seed Jacobian and the twist sharpen the Newton cost floor -/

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


namespace KAMCost

open PlasmaLean.Circular.CoilControl.Newton

theorem twist_floor (p : Scale) (t : p.m ≤ p.M) : 10616832 ≤ p.K := by
  obtain ⟨g,l⟩ := divisor_floor p
  have v := (mul_le_mul_of_nonneg_left l p.hM)
  have r : 1 ≤ Scale.Cr p.γ p.M := by
    have h := mul_nonneg p.hM (le_trans (by norm_num) l)
    exact le_add_of_nonneg_right h
  have b : 3538944 ≤ Scale.Cβ p.γ p.M p.m := by
    rw [Scale.Cβ,le_div_iff₀ p.hm,Scale.Cr]
    linarith only [v,t]
  have y : Scale.Cr p.γ p.M ≤ Scale.Cβ p.γ p.M p.m * p.M := by
    refine le_trans (b:=Scale.Cβ p.γ p.M p.m * p.m) ?_
      (mul_le_mul_of_nonneg_left t (le_trans (by norm_num) b))
    rw [Scale.Cβ,div_mul_cancel₀ _ p.hm.ne']
  have c : 2 ≤ Scale.C₂ p.γ p.M p.m := by
    unfold Scale.C₂
    linarith only [r,y]
  have z : 4 ≤ Scale.C₂ p.γ p.M p.m / p.γ := (le_div_iff₀ p.hp).mpr
    (by linarith only [g,c])
  unfold Scale.K Scale.C
  linarith only [l,b,z]


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

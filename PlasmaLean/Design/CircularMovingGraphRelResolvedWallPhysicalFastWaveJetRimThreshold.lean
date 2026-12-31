/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimContinuity

/-! # Threshold bounds for multiplicative refits of the exposure prediction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


theorem wavePair_scale (r : Physical d L hi α K) (p : b.Q ≤ L) (h : ∀ i, 0 ≤ α i)
    (g : MeasurableSet D) {z T : ℝ} (m : 0 < T) (a : 0 < amplitude r D e)
    (k : Tracks (polarized r D e) (fun t => z * Sensor.price D e (wavePair r t)) η T) :
    1 ≤ (1+η)*z := by
  let H := fun t => Sensor.price D e (wavePair r t)
  have f : Continuous H := by
    unfold H Sensor.price
    exact (continuous_const.mul ((((Sensor.probe D e).continuous.comp
      (wavePair_continuous r p)).norm).pow 2)).div_const 8
  have j : Tendsto H (𝓝[>] 0) (𝓝 (Sensor.price D e (coefficient r (α 0) (α 2)))) := by
    have l := f.continuousAt (x:=0)
    rw [ContinuousAt,show H 0 = _ from congrArg (Sensor.price D e) (wavePair_zero r)] at l
    exact l.mono_left nhdsWithin_le_nhds
  have b := (quartic_limit D e r p h g).1
  have y : 0 < Sensor.price D e (coefficient r (α 0) (α 2)) := by
    have u : 0 < pressureUnit*SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
    exact div_pos (mul_pos u (pow_pos a 2)) (by norm_num)
  apply le_of_mul_le_mul_right _ y
  rw [one_mul]
  apply le_of_tendsto_of_tendsto b (j.const_mul _)
  filter_upwards [Ioc_mem_nhdsGT m] with t i
  rw [div_le_iff₀ (pow_pos i.1 _)]
  unfold H
  linarith only [(abs_le.mp (k t i)).2]

theorem wavePair_fit_floor (r : Physical d L hi α K) (p : b.Q ≤ L) (h : ∀ i, 0 ≤ α i)
    (g : MeasurableSet D) (j : η ∈ Ioo (0:ℝ) 1) (u : 0 < amplitude r D e)
    {z T : ℝ} (w : T ≤ 10)
    (k : Tracks (polarized r D e) (fun t => z*Sensor.price D e (wavePair r t)) η T)
    (i : t ∈ Ioc (0:ℝ) T) :
    fractionFit η * ‖Sensor.probe D e (wavePair r t)‖ ≤ ‖Sensor.probe D e (signature r t)‖ := by
  let H := z * Sensor.price D e (wavePair r t)
  have a : Sensor.price D e (wavePair r t) ≤ (1+η)*H := by
    have l := wavePair_scale D e r p h g (i.1.trans_le i.2) u k
    have o : 0 ≤ Sensor.price D e (wavePair r t) := by
      have e : 0 < pressureUnit*SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
      unfold Sensor.price
      positivity
    exact (le_mul_of_one_le_left o l).trans_eq (mul_assoc ..)
  have b : (1-η)*H ≤ Sensor.price D e (signature r t) := by
    rw [← (normalized_energy D e r g ⟨i.1.le,i.2.trans w⟩).1,
      le_div_iff₀ (pow_pos i.1 _)]
    linarith only [(abs_le.mp (k t i)).1]
  have x : 0 < 1-η := sub_pos.mpr j.2
  have y : 0 < 1+η := add_pos zero_lt_one j.1
  have c : 0 < pressureUnit * SI.light^3 / 8 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,fractionFit,Real.sq_sqrt (div_pos x y).le,div_mul_eq_mul_div,
    div_le_iff₀ y]
  apply le_of_mul_le_mul_left _ c
  have y := mul_le_mul_of_nonneg_right b y.le
  have x := mul_le_mul_of_nonneg_left a x.le
  unfold Sensor.price at y x
  linarith only [x,y]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

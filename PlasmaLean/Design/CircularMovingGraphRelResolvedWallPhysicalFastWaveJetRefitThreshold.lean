/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetAmplitude

/-! # Any constant quartic fit controls the true launch amplitude -/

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


def fractionFit (η : ℝ) := Real.sqrt ((1-η)/(1+η))

theorem fractionFit_pos (j : η ∈ Ioo (0:ℝ) 1) : 0 < fractionFit η :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr j.2) (add_pos zero_lt_one j.1))

theorem fit_floor (r : Physical d L hi α K) (p : b.Q ≤ L) (h : ∀ i, 0 ≤ α i)
    (g : MeasurableSet D) (j : η ∈ Ioo (0:ℝ) 1)
    {H T : ℝ} (w : T ≤ 10) (k : Tritium.Fits (polarized r D e) H η T)
    (i : t ∈ Ioc (0:ℝ) T) :
    fractionFit η * amplitude r D e ≤ ‖Sensor.probe D e (signature r t)‖ := by
  have m := i.1.trans_le i.2
  have a : Sensor.price D e (coefficient r (α 0) (α 2)) ≤ (1+η)*H := by
    apply le_of_tendsto (quartic_limit D e r p h g).1
    filter_upwards [Ioc_mem_nhdsGT m] with u f
    rw [div_le_iff₀ (pow_pos f.1 _)]
    linarith only [(abs_le.mp (k u f)).2]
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
  unfold amplitude
  linarith only [x,y]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

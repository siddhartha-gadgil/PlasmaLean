/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinGeometry

/-! # Absolute magnetic cost of the sufficient conduction criterion -/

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


namespace Conduction

open Bath.Burn.Rel.Einstein Grey

open Real
variable {τ b ρ Λ η h σ U ε : ℝ} {d : Device τ b} {κ : ℝ≥0}

theorem magnetic_scale : 0.14 < magneticUnit Gyro.epsVac := by
  rw [magneticUnit,lt_div_iff₀ light_pos,electricUnit]
  apply Real.lt_sqrt (by have := light_pos; positivity) |>.mpr
  norm_num [SI.light,Fusion.keV,Gyro.epsVac]

theorem area_floor (κ : ℝ≥0) : 1568 ≤ cost κ := by
  unfold cost
  have a : 3 ≤ Real.pi := Real.pi_gt_three.le
  refine le_trans (b:=((2*3+1)^2 * (0+2)^3 * (3*4/3):ℝ)) (by norm_num) ?_
  gcongr
  exact NNReal.coe_nonneg _

theorem two_face_floor (κ : ℝ≥0) : 2.4e13 ≤ twoFaceCost κ := by
  have a := area_floor (2*κ)
  have b := area_floor (2*(2*κ))
  unfold twoFaceCost SI.light
  linarith only [a,b]

theorem denominator_cap (r : 0 < ρ) (u : ρ ≤ 2) :
    2*Real.pi*ρ*ρ/pulsePermeability ≤ 4.2e5 := by
  have a := Real.pi_lt_d2.le
  refine le_trans (b:=2*3.15*2*2/pulsePermeability) ?_ ?_
  · have := pulsePermeability_pos
    gcongr
  norm_num [pulsePermeability,pressureUnit,Fusion.keV]

private theorem high_floor (l : ℝ) (r : 0 < ρ) (u : ρ ≤ 2) (p : 0 < h)
    (v : h ≤ 1) (e : 0 < η) (large : threshold τ Gyro.epsVac η h ρ κ < l) :
    2.5e15 < η * (magneticUnit Gyro.epsVac * (l/2)) := by
  have k : 0 < 2*π*ρ*ρ / pulsePermeability := by
    have := pulsePermeability_pos
    positivity
  have y := magnetic_positive Gyro.eps_pos
  have z := twoFaceCost_pos κ
  have i : 4.8e9 ≤ carrierSI := by norm_num [carrierSI,SI.light]
  have c : 0 < carrierSI := lt_of_lt_of_le (by norm_num) i
  unfold threshold at large
  have w := (div_lt_iff₀ (mul_pos e p)).mp (max_lt_iff.mp ((div_lt_iff₀ k).mp large)).2
  have g : 0 < l := pos_of_mul_pos_left
    (pos_of_mul_pos_left (lt_trans (by positivity) w) (mul_pos e p).le) k.le
  have low : 4.8e9 * 2.4e13 * 0.14 ≤ carrierSI * twoFaceCost κ * magneticUnit Gyro.epsVac :=
    mul_le_mul (mul_le_mul i (two_face_floor κ) (by norm_num) c.le)
      magnetic_scale.le (by norm_num) (by positivity)
  have upper : l * (2*π*ρ*ρ/pulsePermeability) * (η*h) ≤ l*4.2e5*(η*1) := by
    have q := denominator_cap r u
    gcongr
  have j := low.trans_lt (w.trans_le upper)
  have m := mul_le_mul_of_nonneg_right magnetic_scale.le (mul_pos e g).le
  linarith only [j,m]

/-- The construction's *sufficient* threshold alone has an enormous
cost, even before increasing the field to satisfy further tests.
This is not a necessary field for small conduction current. -/
theorem MagneticBall.tuned_floor (a : MagneticBall d ρ Λ)
    (b : RelativeDesign d h Gyro.epsVac η Λ) (p : 0 < h) (e : 0 < η)
    (large : threshold τ Gyro.epsVac η h ρ κ < d.l) :
    2.5e15 < η * (magneticUnit Gyro.epsVac * (d.l/2)) :=
  high_floor d.l a.radius a.small p b.small e large

theorem GyroScenarios.tuned_floor (a : GyroScenarios d h U η ρ σ)
    (r : 0 < ρ) (p : 0 < h) (e : 0 < η)
    (large : threshold τ Gyro.epsVac η h ρ κ < d.l) :
    2.5e15 < η * (magneticUnit Gyro.epsVac * (d.l/2)) :=
  high_floor d.l r a.geometry.2 p a.geometry.1 e large

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

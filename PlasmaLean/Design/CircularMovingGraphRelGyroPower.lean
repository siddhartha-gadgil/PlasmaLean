/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPair
public import PlasmaLean.Design.CircularMovingGraphRelSpatialUnits

/-! # An optically thin cyclotron benchmark in the pulse units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro

/-- CODATA 2022 central values define this benchmark. -/
def thomson : ℝ := 6.6524587051e-29

def epsVac : ℝ := 8.8541878188e-12

/-- The isotropic pitch average of the classical Liénard power is
(4/3) σ_T c U_B β²γ². The coefficient converts the product of the
squared field in tesla and β²γ² to keV per second. Absorption and
returning radiation have to be specified separately. -/
def coefficient (ε : ℝ) :=
  2 * thomson * ε * SI.light ^ 3 / (3 * Fusion.keV)

theorem coefficient_si {ε : ℝ} (p : 0 < ε) (B : ℝ) :
    coefficient ε * B^2 * Fusion.keV =
      (4/3) * thomson * SI.light * (B^2 / (2*permeability ε)) := by
  have k : 0 < Fusion.keV := by norm_num [Fusion.keV]
  have c := light_pos
  unfold coefficient permeability
  field_simp
  ring

theorem eps_pos : 0 < epsVac := by norm_num [epsVac]

theorem coefficient_range : coefficient epsVac ∈ Icc (66:ℝ) 66.1 := by
  norm_num [coefficient,epsVac,thomson,SI.light,Fusion.keV]

/-- Squared proper velocity in light-speed units on the mass shell. -/
def properSq (m k : ℝ) := k*(2*m+k)/m^2

theorem momentum (m : ℝ) (p : Space) :
    properSq m (shellK m p) = ‖p‖^2/m^2 := by
  have h : (m + shellK m p)^2 = m^2+‖p‖^2 := by
    unfold shellK
    rw [add_sub_cancel,sq_sqrt (by positivity)]
  exact congrArg (· / m^2) (by linarith only [h] : shellK m p*(2*m+shellK m p) = ‖p‖^2)

theorem pressure_pair {m k : ℝ} (p : 0 < m) (h : 0 ≤ k) :
    properSq m k = 2 * ((m+k)/m^2) * pressureAt m k := by
  have j := add_pos_of_pos_of_nonneg p h
  unfold properSq pressureAt
  field_simp

/-- The lower affine bound uses only pressure and works without
assuming a Maxwellian profile. -/
theorem tangent {m k : ℝ} (p : 0 < m) (h : 0 ≤ k) (u : ℝ) :
    2 * ((m+2*u)*pressureAt m k-u^2) / m^2 ≤ properSq m k := by
  have a : 0 ≤ pressureAt m k := by unfold pressureAt; positivity
  have b : pressureAt m k ≤ k := by
    rw [← sub_nonneg,(deficits p h).1]
    positivity
  rw [pressure_pair p h]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right b a,sq_nonneg (pressureAt m k-u)]

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

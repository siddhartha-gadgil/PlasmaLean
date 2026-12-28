/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticBall

/-! # A uniform lower bound for the root mean square magnetic field -/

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
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable {κ : ℝ≥0} {ρ : ℝ}

/-- The physical volume coefficient is the same one used for the
population guarantee. -/
theorem axis_ball_volume (ρ : ℝ) (pl : 0 < Λ) :
    volume.real (axisBall ρ Λ) = (SI.light*Λ)^3 * (countFloor ρ / 2) := by
  have e := integral_pullback (fun _ => (1:ℝ)) (ball (circle 0) (ρ/2)) (mul_pos light_pos pl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  rw [axisBall,e,countFloor]
  ring

/-- A fixed reference ball on which the mean square estimate is
valid. Unlike a tube with a pointwise lower bound, this ball can be
chosen before the magnetic target and conduction tolerance. -/
structure MagneticBall (d : Device τ b) (ρ Λ : ℝ) : Prop where
  radius : 0 < ρ
  scale : 0 < Λ
  quiet : axisBall ρ Λ ⊆ quietCore d.v (SI.light*Λ)
  square : volume.real (ball (circle 0) (ρ/2)) * (3*d.l/4)^2 <
    ∫ z in ball (circle 0) (ρ/2), ‖d.v.field d.H z‖^2

theorem Shape.magnetic_ball (d : Device τ b) (pρ : 0 < ρ)
    (sh : Shape κ ρ d.v d.H)
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H)) :
    ∀ᶠ Λ : ℝ in atTop, MagneticBall d ρ Λ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),sh.protected_ball d pρ] with Λ pl ok
  exact ⟨pρ,pl,ok,sh.square d pρ a⟩

theorem MagneticBall.volume_pos (u : MagneticBall d ρ Λ) : 0 < volume.real (axisBall ρ Λ) := by
  rw [axis_ball_volume ρ u.scale]
  exact mul_pos (pow_pos (mul_pos light_pos u.scale) _) (half_pos (countFloor_pos u.radius))

/-- An energy estimate in SI units valid throughout the ten seconds. -/
theorem MagneticBall.energy (u : MagneticBall d ρ Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (h : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    volume.real (axisBall ρ Λ) * (magneticUnit ε * (3*d.l/4))^2 <
      ∫ z in axisBall ρ Λ, ‖run.system.B t z‖^2 := by
  rw [axis_ball_volume _ u.scale,axisBall,squared_field_dilation run u.scale h t ht
    measurableSet_ball u.quiet]
  have a := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left u.square
    (pow_pos (magnetic_positive he) 2)) (pow_pos (mul_pos light_pos u.scale) 3)
  rw [countFloor]
  exact lt_of_eq_of_lt (by ring) a

/-- The field RMS dominates three quarters of the SI reference
amplitude on the whole ball. No pointwise conclusion on this entire
ball is needed. -/
theorem MagneticBall.rms (u : MagneticBall d ρ Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (h : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    magneticUnit ε * (3*d.l/4) <
      Real.sqrt ((∫ z in axisBall ρ Λ, ‖run.system.B t z‖^2) / volume.real (axisBall ρ Λ)) := by
  have a := u.energy run he h t ht
  rw [mul_comm] at a
  exact Real.lt_sqrt_of_sq_lt ((lt_div_iff₀ u.volume_pos).mpr a)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticEnergy
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import PlasmaLean.Theory.Fields.QSContinuation

/-! # A mean square magnetic bound on a ball of uniform reference size -/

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

open InnerProductSpace

/-- The mean square of a harmonic vector field dominates its square
at the centre, by the mean value identity and a supporting affine
minorant of the square norm. -/
theorem harmonic_square {B : Space → Space} {z : Space} {R : ℝ}
    (har : HarmonicOnNhd B (closedBall z R)) :
    volume.real (ball z R) * ‖B z‖^2 ≤ ∫ x in ball z R, ‖B x‖^2 := by
  have c := har.contDiffOn.continuousOn
  have i : IntegrableOn B (ball z R) :=
    (c.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have j : IntegrableOn (fun x => ‖B x‖^2) (ball z R) :=
    ((c.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have k : IntegrableOn (fun x => 2 * ⟪B z,B x⟫) (ball z R) :=
    (i.const_inner (B z)).const_mul 2
  have a : IntegrableOn (fun _ => ‖B z‖^2) (ball z R) :=
    integrableOn_const measure_ball_lt_top.ne
  have e : ∫ x in ball z R, 2 * ⟪B z,B x⟫ - ‖B z‖^2 =
      volume.real (ball z R) * ‖B z‖^2 := by
    rw [integral_sub k a,integral_const_mul,integral_inner i,har.setIntegral_ball_eq,
      real_inner_smul_right,real_inner_self_eq_norm_sq,setIntegral_const,smul_eq_mul]
    ring
  rw [← e]
  refine setIntegral_mono_on (k.sub a) j measurableSet_ball ?_
  intro x _
  have h := sq_nonneg ‖B z - B x‖
  rw [norm_sub_sq_real] at h
  change 2 * ⟪B z,B x⟫ - ‖B z‖^2 ≤ ‖B x‖^2
  linarith only [h]

variable {τ b ρ : ℝ} {κ : ℝ≥0}

/-- Shape gives a ball of radius ρ/2, independent of the chosen
amplitude. The axis estimate controls its magnetic square integral
without any upper gradient bound. -/
theorem Shape.square (d : Device τ b) (pρ : 0 < ρ)
    (sh : Shape κ ρ d.v d.H)
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H)) :
    volume.real (ball (circle 0) (ρ/2)) * (3*d.l/4)^2 <
      ∫ z in ball (circle 0) (ρ/2), ‖d.v.field d.H z‖^2 := by
  have p := d.wall.pressure.1
  have e := (abs_lt.mp (a.axis 0)).1
  rw [Real.cos_zero,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le] at e
  have lower : 3/4 < d.l⁻¹ * ‖d.v.field d.H (circle 0)‖ := by linarith only [e]
  rw [lt_inv_mul_iff₀ p] at lower
  have h : 3*d.l/4 < ‖d.v.field d.H (circle 0)‖ := by linarith only [lower]
  have b : 0 < volume.real (ball (circle 0) (ρ/2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (half_pos pρ)).ne' measure_ball_lt_top.ne
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity)
    (by decide : 2 ≠ 0)) b).trans_le
      (harmonic_square (d.vac.harmonicOnNhd.mono (sh.inner_ball d.wall pρ)))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

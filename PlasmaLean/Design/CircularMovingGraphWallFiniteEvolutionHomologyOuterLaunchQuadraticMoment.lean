/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticAverage

/-! # A first moment whose tangential derivative tilts the sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {N : Plane → Space} {e z : Plane} {L : ℝ}


def moment (N : Plane → Space) (e : Plane) (L : ℝ) (z : Plane) : Space :=
  ∫ t in (0:ℝ)..L, t • N (z+t • e)

theorem moment_integrand {n : ℕ∞ω} (c : ContDiff ℝ n N) (e : Plane) :
    ContDiff ℝ n (Function.uncurry (fun z (t : ℝ) => t • N (z+t • e))) :=
  contDiff_snd.smul (c.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const)))

theorem moment_smooth (c : ContDiff ℝ 14 N) (e : Plane) (L : ℝ) :
    ContDiff ℝ 14 (moment N e L) := by
  exact mean_regular 14 (moment_integrand c e) L

theorem moment_derivative (c : ContDiff ℝ 1 N) (e z : Plane) (L : ℝ) :
    fderiv ℝ (moment N e L) z e = L • N (z+L • e) -
      ∫ t in (0:ℝ)..L, N (z+t • e) := by
  let R := fun t : ℝ => z+t • e
  have j : Continuous R := continuous_const.add (continuous_id.smul continuous_const)
  let M := fun t : ℝ => t • fderiv ℝ N (R t)
  have d : Continuous (fun t => fderiv ℝ N (R t)) :=
    (c.continuous_fderiv one_ne_zero).comp j
  have g : Continuous M := continuous_id.smul d
  have i : HasFDerivAt (moment N e L) (∫ t in (0:ℝ)..L, M t) z := by
    have b (t : ℝ) : fderiv ℝ (fun x => t • N (x+t • e)) z = M t :=
      (((c.differentiable one_ne_zero (R t)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜:=ℝ) z).add_const (t • e))).const_smul t).fderiv
    simp_rw [← b]
    exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume)
      univ_mem (moment_integrand c e).contDiffOn
  rw [i.fderiv]
  let Y := fun t => fderiv ℝ N (R t) e
  have h (t : ℝ) : HasDerivAt (N ∘ R) (Y t) t := by
    have p : HasDerivAt R e t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add z)
    exact (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t p
  have y := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (a:=(0:ℝ)) (b:=L) (u:=id) (u':=fun _ => (1:ℝ)) (v:=N ∘ R) (v':=Y)
    (fun t _ => hasDerivAt_id t) (fun t _ => h t) intervalIntegrable_const
    ((d.clm_apply continuous_const).intervalIntegrable _ _)
  have b := (ContinuousLinearMap.apply ℝ Space e).intervalIntegral_comp_comm
    (g.intervalIntegrable (μ:=volume) 0 L)
  change (∫ t in (0:ℝ)..L, t • Y t) = (∫ t in (0:ℝ)..L, M t) e at b
  rw [← b]
  simpa only [id_eq,zero_smul,sub_zero,one_smul,Function.comp_apply,R] using y

theorem moment_positive (c : ContDiff ℝ 1 N) (p : 0 < L) (u : ∀ z, ‖N z‖ = 1)
    (b : N (z+L • e) = N z)
    (d : ∃ t ∈ Icc (0:ℝ) L, N (z+t • e) ≠ N z) :
    0 < ⟪fderiv ℝ (moment N e L) z e,N z⟫ := by
  let v := fun t : ℝ => N z - N (z+t • e)
  have i : Continuous (fun t : ℝ => N (z+t • e)) := by fun_prop
  have j : Continuous v := continuous_const.sub i
  have h : fderiv ℝ (moment N e L) z e = ∫ t in (0:ℝ)..L, v t := by
    rw [moment_derivative c,b,intervalIntegral.integral_sub intervalIntegrable_const
      (i.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero]
  rw [h,real_inner_comm]
  change 0 < innerSL ℝ (N z) (∫ t in (0:ℝ)..L, v t)
  rw [← (innerSL ℝ (N z)).intervalIntegral_comp_comm (j.intervalIntegrable _ _)]
  have q (t : ℝ) : innerSL ℝ (N z) (v t) = ‖v t‖^2 / 2 := by
    change ⟪N z,N z - N (z+t • e)⟫ = ‖N z - N (z+t • e)‖^2/2
    rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,u,u]
    ring
  simp_rw [q]
  apply intervalIntegral.integral_pos p (by fun_prop) (fun _ _ => by positivity)
  obtain ⟨t,r,y⟩ := d
  have h : 0 < ‖v t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr y.symm)
  exact ⟨t,r,by positivity⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

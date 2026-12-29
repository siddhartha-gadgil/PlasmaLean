/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDifferentiate

/-! # Angular transport against the relativistic velocity test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}

open Angular RelBackground
variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}


open Vacuum Fields.QSRank Rel.Mild.Column.Change

def spin (B : Space) := crossBilinear.flip B

theorem spin_perp (B p : Space) : ⟪p,spin B p⟫ = 0 := by
  change ⟪p,Fields.cross p B⟫ = 0
  simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
  ring

theorem spin_cycle (B p e : Space) : ⟪e,spin B p⟫ = ⟪Fields.cross B e,p⟫ := by
  change ⟪e,Fields.cross p B⟫ = _
  simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
  ring

theorem spin_div (B : Space) (p : Space) : fieldDiv (spin B) p = 0 := by
  rw [fieldDiv,(spin B).fderiv]
  simp [divOp,Fin.sum_univ_three,coordVec,spin,crossBilinear_apply,Fields.cross,crossProduct]

theorem zero_spin (B : Space) : ZeroDiv (spin B) := by
  intro f h k
  have t (p : Space) : fieldDiv (fun y => f y • spin B y) p =
      fderiv ℝ f p (spin B p) := by
    rw [fieldDiv_smul (h.differentiable one_ne_zero _) (spin B).differentiableAt,
      spin_div,mul_zero,add_zero,QSRank.along]
  simp_rw [← t]
  exact integral_fieldDiv_eq_zero (h.smul (spin B).contDiff) (k.smul_right (f':=⇑(spin B)))

def probe (m : ℝ) (e p : Space) := ⟪e,p⟫ / (m^2 + ‖p‖^2)

theorem probe_c {m : ℝ} (p : 0 < m) (e : Space) : ContDiff ℝ 1 (probe m e) :=
  (contDiff_const.inner ℝ contDiff_id).div
    (contDiff_const.add (ContDiff.norm_sq ℝ contDiff_id)) fun _ => by positivity

theorem spin_probe {m : ℝ} (u : 0 < m) (e B p : Space) :
    fderiv ℝ (probe m e) p (spin B p) =
      ⟪Fields.cross B e,V m p⟫ / Collision.H m p := by
  let D := fun p : Space => m^2 + ‖p‖^2
  have a : DifferentiableAt ℝ D p := (contDiff_const.add
    (ContDiff.norm_sq ℝ contDiff_id) : ContDiff ℝ 1 D).differentiable one_ne_zero p
  have d : fderiv ℝ D p (spin B p) = 0 := by
    unfold D
    rw [fderiv_const_add,fderiv_norm_sq_apply]
    simp [spin_perp]
  have g : probe m e * D = ⇑(innerSL ℝ e) := by
    funext p
    simp only [Pi.mul_apply,probe,D]
    exact div_mul_cancel₀ _ (by positivity)
  have h := congrArg (fun f => fderiv ℝ f p (spin B p)) g
  change fderiv ℝ (probe m e * D) p (spin B p) = fderiv ℝ (innerSL ℝ e) p (spin B p) at h
  rw [fderiv_mul ((probe_c u e).differentiable one_ne_zero p) a,(innerSL ℝ e).fderiv] at h
  simp only [add_apply,smul_apply,d,smul_eq_mul,
    mul_zero,zero_add] at h
  change _ = ⟪e,spin B p⟫ at h
  rw [spin_cycle] at h
  have j : Collision.H m p ^ 2 = D p := Real.sq_sqrt (by positivity)
  rw [V,real_inner_smul_right,← h]
  have w := Collision.H_pos u p
  rw [← j]
  field_simp

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

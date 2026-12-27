/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineWall

/-! # Magnetic gradient jumps under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical
open MaxwellGroup.Kirchhoff

variable {B A : Space → Space} {F G : Map3} {J N : Ray → Map3} {L M : ℝ}

theorem regular_scale (b : RegularBound B M) (l : 1 ≤ L) :
    RegularBound (B ∘ Dilation.back L) M := by
  have p : 0 < L := one_pos.trans_le l
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')).ae b]
    with x h
  refine ⟨h.1,?_⟩
  change ‖fderiv ℝ (fun y => B (L⁻¹ • y)) x‖ ≤ M
  rw [fderiv_comp_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ l)).trans h.2

theorem Gradients.scale (r : Gradients B F G J N) (pl : 0 < L) :
    Gradients (B ∘ Dilation.back L) (L • F) (L • G) J N := by
  intro θ T ct kt
  let Z := fun x : Space => T (L • x)
  have c : ContDiff ℝ 1 Z := by unfold Z; fun_prop
  have k : HasCompactSupport Z := by
    let e : Space ≃ₜ Space := ⟨⟨fun x => L • x,fun x => L⁻¹ • x,
      inv_smul_smul₀ pl.ne',smul_inv_smul₀ pl.ne'⟩,by fun_prop,by fun_prop⟩
    exact kt.comp_homeomorph e
  have b (F J : Map3) : surface (L • F) J T = L^2 * surface F J Z := by
    simp only [surface,faceJac_dilate,Pi.smul_apply,smul_eq_mul,Z,mul_assoc,
      integral_const_mul]
  have q (x : Space) : directional (B ∘ Dilation.back L) T θ x =
      L⁻¹ * directional B Z θ (L⁻¹ • x) := by
    simp only [directional,Z,Function.comp_def,Dilation.back,fderiv_comp_smul,
      smul_apply,smul_inv_smul₀ pl.ne',
      real_inner_smul_left,real_inner_smul_right]
    field_simp
  obtain ⟨a,g⟩ := r θ Z c k
  refine ⟨((a.comp_smul (inv_ne_zero pl.ne')).const_mul _).congr (ae_of_all _ fun x =>
    (q x).symm),?_⟩
  simp_rw [q]
  rw [b,b,← mul_add,← g,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (directional B Z θ) pl.le,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  field_simp

theorem Gradients.shift (r : Gradients B F G J N) (θ : Ray)
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (y : Space) :
    Integrable (fun x => ⟪B x,fderiv ℝ A (x-y) (θ:Space)⟫ +
      ⟪fderiv ℝ B x (θ:Space),A (x-y)⟫) ∧
    (∫ x, ⟪B x,fderiv ℝ A (x-y) (θ:Space)⟫ + ⟪fderiv ℝ B x (θ:Space),A (x-y)⟫) =
      surface G (N θ) (fun x => A (x-y)) + surface F (J θ) (fun x => A (x-y)) := by
  have h (x : Space) : fderiv ℝ (fun z => A (z-y)) x = fderiv ℝ A (x-y) :=
    ((c.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)).fderiv
  have e := r θ (fun x => A (x-y))
    (by fun_prop) (k.comp_homeomorph (Homeomorph.subRight y))
  unfold directional at e
  simpa only [h] using e

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

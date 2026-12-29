/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Potential

/-! # Transport of reference charts by twice differentiable diffeomorphisms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {X Y Z : Space → Space}
    {K U V D W : Set Space} {l μ p q δ H : ℝ} {f g : Label} {E : ℝ}

theorem moved_d (i : CurvedFace) (c : ContDiff ℝ 2 Ψ) (q : Plane) :
    fderiv ℝ (movedPoint Ψ i) q =
      (fderiv ℝ Ψ (i.toTestFace.map q)).comp (fderiv ℝ i.toTestFace.map q) :=
  fderiv_comp q (c.differentiable (by norm_num) _)
    ((show ContDiff ℝ 1 i.toTestFace.map from i.ak.contDiff).differentiable one_ne_zero _)

theorem moved_imm (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (q : Plane) :
    Function.Injective (fderiv ℝ (movedPoint Ψ i) q) := by
  rw [moved_d i c]
  exact (iv _).injective.comp (i.emb.immersion q)

theorem jacobian_pos (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (q : Plane) :
    0 < faceJac (movedPoint Ψ i) q :=
  Real.sqrt_pos.mpr (surface_gram_pos (moved_imm i c iv q))

theorem jacobian_smooth (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    ContDiff ℝ 1 (faceJac (movedPoint Ψ i)) := by
  have d := (c.comp (show ContDiff ℝ 2 i.toTestFace.map from i.ak.contDiff)).fderiv_right
    (m := 1) (by norm_num)
  have a := d.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := d.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact (((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).sqrt
    fun q => (surface_gram_pos (moved_imm i c iv q)).ne'

theorem inverse_smooth (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    ContDiff ℝ 1 (fun x => (fderiv ℝ Ψ x).inverse) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((iv x).contDiffAt_map_inverse (n := 1)).comp x
      (c.fderiv_right (m := 1) (by norm_num)).contDiffAt

theorem normal (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    ContDiff ℝ 1 (movedNormal Ψ i) ∧ ∀ q, ‖movedNormal Ψ i q‖ = 1 := by
  have ne (q : Plane) : conormal Ψ i q ≠ 0 := by
    intro z
    let J := fderiv ℝ Ψ (i.toTestFace.map q)
    have e := congrArg (fun w => ⟪w,J (i.N q)⟫) z
    change ⟪J.inverse.adjoint (i.N q),J (i.N q)⟫ = ⟪(0:Space),J (i.N q)⟫ at e
    rw [ContinuousLinearMap.adjoint_inner_left,(iv _).inverse_apply_self,
      real_inner_self_eq_norm_sq,i.unit,inner_zero_left] at e
    norm_num at e
  have s : ContDiff ℝ 1 (conormal Ψ i) := by
    have ci := inverse_smooth c iv
    exact (ContinuousLinearMap.adjoint.contDiff.comp (ci.comp i.ak.contDiff)).clm_apply
      i.normal_analytic.contDiff
  exact ⟨((s.norm ℝ ne).inv fun q => norm_ne_zero_iff.mpr (ne q)).smul s,fun q => by
    rw [movedNormal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne q))]⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

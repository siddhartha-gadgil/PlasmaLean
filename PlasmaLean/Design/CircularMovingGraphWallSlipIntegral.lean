/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipPointwise

/-! # Integrating the quadratic correction for a conserving plasma slide -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

variable {V B U : Space → Space} {h : Space → ℝ} {D Ω : Set Space} {γ : ℝ}

/-- The uncorrected energy is continuous wherever the material Jacobian is positive. -/
private theorem slip_base_cont (cv : ContDiff ℝ 2 V) (cb : ContinuousOn B D) (p γ r : ℝ)
    (pj : ∀ x ∈ D, 0 < pathJac V r x) : ContinuousOn (material V B p γ r) D := by
  have cj : ContinuousOn (pathJac V r) D := ((pathJac_smooth cv).continuous.comp
    ((continuous_const (y := r)).prodMk continuous_id)).continuousOn
  have cw := (cv.continuous_fderiv (by norm_num)).continuousOn.clm_apply cb
  have cn := (cb.add ((continuousOn_const (c := r)).smul cw)).norm.pow 2
  have cp := cj.rpow_const (p := 1 - γ) (fun x hx => Or.inl (pj x hx).ne')
  exact (cn.div cj (fun x hx => (pj x hx).ne')).add
    ((continuousOn_const.mul cp).div_const (γ - 1))

/-- An exact integral identity. At nonzero r the two conserved moments
eliminate every potentially singular term in the normalized difference. -/
theorem slip_divided (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cb : ContinuousOn B (closure D)) (cu : ContinuousOn U (closure D))
    (ch : ContinuousOn h (closure D)) (p : ℝ) (hg : 1 < γ) {r : ℝ} (nr : r ≠ 0)
    (pj : ∀ x ∈ closure D, 0 < pathJac V r x) (pm : ∀ x ∈ closure D, 0 < 1 + r * h x)
    (cr : ContinuousOn (slipRemainder V B U h p γ r) (closure D))
    (ub : (∫ x in D, ⟪B x, U x⟫) = 0) (mass : (∫ x in D, h x) = 0) :
    ((∫ x in D, slipMaterial V B U h p γ r x) - (∫ x in D, material V B p γ r x)) / r ^ 2 =
      ∫ x in D, slipRemainder V B U h p γ r x := by
  have int {f : Space → ℝ} (cf : ContinuousOn f (closure D)) : IntegrableOn f D volume :=
    (cf.integrableOn_compact cp).mono_set subset_closure
  have ia := int (slip_base_cont cv cb p γ r pj)
  have ib := (int (cb.inner (𝕜 := ℝ) cu)).const_mul (2 * r)
  have ih := (int ch).const_mul (2 * γ * p * r / (γ - 1))
  have ir := (int cr).const_mul (r ^ 2)
  have it : IntegrableOn (fun x => 2 * r * ⟪B x, U x⟫ +
      2 * γ * p * r / (γ - 1) * h x) D volume := ib.add ih
  have ix : IntegrableOn (fun x => 2 * r * ⟪B x, U x⟫ +
      2 * γ * p * r / (γ - 1) * h x + r ^ 2 * slipRemainder V B U h p γ r x) D volume :=
    it.add ir
  have e : (∫ x in D, slipMaterial V B U h p γ r x) =
      (∫ x in D, material V B p γ r x) + (2 * r * (∫ x in D, ⟪B x, U x⟫) +
      2 * γ * p * r / (γ - 1) * (∫ x in D, h x) +
      r ^ 2 * (∫ x in D, slipRemainder V B U h p γ r x)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ib ih, ← integral_add it ir, ← integral_add ia ix]
    refine setIntegral_congr_fun md ?_
    intro x hx
    exact sub_eq_iff_eq_add'.mp
      (slipMaterial_exact V B U h p hg x (pj x (subset_closure hx)) (pm x (subset_closure hx)))
  rw [e, ub, mass, mul_zero, mul_zero, add_zero, zero_add, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 nr)]

/-- A C¹ background on an open neighbourhood has continuous frozen
variation on the full closed cell. -/
theorem slip_frozen_cont (cv : ContDiff ℝ 1 V) (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω) :
    ContinuousOn (frozen V B) (closure D) := by
  have c : ContDiffOn ℝ 1 (fun y => cross (V y) (B y)) Ω :=
    (crossBilinear.contDiff.comp cv).contDiffOn.clm_apply cb
  have d := (c.continuousOn_fderiv_of_isOpen op le_rfl).mono sub
  unfold frozen fieldCurl curlOp
  fun_prop

/-- Evaluate the continuous quadratic remainder at zero. The scalar
contraction is the only extra gradient moment used by this step. -/
theorem slipRemainder_integral_zero (cv : ContDiff ℝ 2 V)
    (cp : IsCompact (closure D)) (md : MeasurableSet D) (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (cu : ContinuousOn U (closure D)) (ch : ContinuousOn h (closure D)) (p γ : ℝ)
    (ug : (∫ x in D, ⟪U x, gradient (fun y => ⟪B y, V y⟫) x⟫) = 0) :
    (∫ x in D, slipRemainder V B U h p γ 0 x) =
    (∫ x in D, ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) +
    γ * p * (∫ x in D, h x ^ 2 - 2 * h x * fieldDiv V x) := by
  have cv1 : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have cf := slip_frozen_cont cv1 op sub cb
  have c : ContDiffOn ℝ 1 (fun y => ⟪B y, V y⟫) Ω := cb.inner ℝ cv1.contDiffOn
  have cg : ContinuousOn (gradient (fun y => ⟪B y, V y⟫)) (closure D) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
      ((c.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
  have int {f : Space → ℝ} (cf : ContinuousOn f (closure D)) : IntegrableOn f D volume :=
    (cf.integrableOn_compact cp).mono_set subset_closure
  have ia : IntegrableOn (fun x => ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) D volume :=
    int ((cu.norm.pow 2).add (continuousOn_const.mul (cu.inner cf)))
  have ig := (int (cu.inner (𝕜 := ℝ) cg)).const_mul 2
  have is : IntegrableOn (fun x => ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫ +
      2 * ⟪U x, gradient (fun y => ⟪B y, V y⟫) x⟫) D volume := ia.add ig
  have im : IntegrableOn (fun x => γ * p * (h x ^ 2 - 2 * h x * fieldDiv V x)) D volume :=
    int (continuousOn_const.mul ((ch.pow 2).sub
      ((continuousOn_const.mul ch).mul (div_smooth cv).continuous.continuousOn)))
  have e : (∫ x in D, slipRemainder V B U h p γ 0 x) =
      (∫ x in D, ‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) +
      2 * (∫ x in D, ⟪U x, gradient (fun y => ⟪B y, V y⟫) x⟫) +
      γ * p * (∫ x in D, h x ^ 2 - 2 * h x * fieldDiv V x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ia ig,
      ← integral_add is im]
    refine setIntegral_congr_fun md ?_
    intro x hx
    have db := (cb.contDiffAt (op.mem_nhds (sub (subset_closure hx)))).differentiableAt
      one_ne_zero
    exact slipRemainder_zero U h p γ (cv1.differentiable one_ne_zero x) db (curl x hx) (div x hx)
  rw [e, ug, mul_zero, add_zero]

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

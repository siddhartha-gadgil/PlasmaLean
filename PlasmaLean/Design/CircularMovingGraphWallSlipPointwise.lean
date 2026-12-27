/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipThermal

/-! # Exact change of the material energy under a relative plasma motion -/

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

variable {V B U : Space → Space} {h : Space → ℝ} {x : Space}

/-- Material energy in the same normalization as material. The field and
mass factors before applying the common deformation are B + r U and 1 + r h. -/
def slipMaterial (V B U : Space → Space) (h : Space → ℝ) (p γ r : ℝ) (x : Space) :=
  let b := B x + r • U x
  ‖b + r • fderiv ℝ V x b‖ ^ 2 / pathJac V r x +
    2 * p * (pathJac V r x) ^ (1 - γ) * (1 + r * h x) ^ γ / (γ - 1)

/-- With no relative change the material energies agree at every parameter. -/
theorem slipMaterial_trivial (V B : Space → Space) (p γ r : ℝ) :
    slipMaterial V B 0 0 p γ r = material V B p γ r := by
  funext x
  simp [slipMaterial, material]

/-- The common initial state is independent of the relative rates. -/
theorem slipMaterial_zero (V B U : Space → Space) (h : Space → ℝ) (p γ : ℝ) :
    slipMaterial V B U h p γ 0 = material V B p γ 0 := by
  funext x
  simp [slipMaterial, material]

/-- Continuous quotient of the volume increment by the path parameter. -/
def slipDiv (V : Space → Space) (r : ℝ) (x : Space) :=
  fieldDiv V x + r * jacRest V r x

/-- Exact determinant expansion, valid also at zero. -/
theorem slipDiv_eq (V : Space → Space) (r : ℝ) (x : Space) :
    pathJac V r x = 1 + r * slipDiv V r x := by
  rw [pathJac_eq, slipDiv, jacRest]
  ring

/-- Quadratic part of the difference after removing the linear field and mass moments. -/
def slipRemainder (V B U : Space → Space) (h : Space → ℝ) (p γ r : ℝ) (x : Space) :=
  let w := U x + r • fderiv ℝ V x (U x)
  (‖w‖ ^ 2 + 2 * (⟪fderiv ℝ V x (B x), w⟫ + ⟪B x, fderiv ℝ V x (U x)⟫ -
    slipDiv V r x * ⟪B x, U x⟫)) / pathJac V r x +
  slipThermal p γ r (slipDiv V r x) (h x)

/-- Polarization of the magnetic energy under the same linear map for both fields. -/
private theorem slip_polarize (A : Space →L[ℝ] Space) (b u : Space) (r j d : ℝ)
    (pj : 0 < j) (ej : j = 1 + r * d) :
    ‖b + r • u + r • A (b + r • u)‖ ^ 2 / j - ‖b + r • A b‖ ^ 2 / j =
    2 * r * ⟪b, u⟫ + r ^ 2 * ((‖u + r • A u‖ ^ 2 +
      2 * (⟪A b, u + r • A u⟫ + ⟪b, A u⟫ - d * ⟪b, u⟫)) / j) := by
  have e : b + r • u + r • A (b + r • u) = b + r • A b + r • (u + r • A u) := by
    rw [map_add, map_smul, smul_add, smul_add]
    abel
  rw [e, norm_add_sq_real (b + r • A b), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, inner_add_left, real_inner_smul_left, inner_add_right,
    real_inner_smul_right]
  field_simp
  rw [ej]
  ring

/-- The pointwise energy difference with both first-order terms made explicit. -/
theorem slipMaterial_exact (V B U : Space → Space) (h : Space → ℝ) (p : ℝ)
    {γ r : ℝ} (hg : 1 < γ) (x : Space) (pj : 0 < pathJac V r x) (pm : 0 < 1 + r * h x) :
    slipMaterial V B U h p γ r x - material V B p γ r x =
      2 * r * ⟪B x, U x⟫ + 2 * γ * p * r / (γ - 1) * h x +
      r ^ 2 * slipRemainder V B U h p γ r x := by
  unfold slipMaterial material slipRemainder
  dsimp only
  rw [add_sub_add_comm, slip_polarize _ _ _ r _ _ pj (slipDiv_eq V r x),
    slipThermal_exact p hg pj pm (slipDiv_eq V r x)]
  ring

/-- The gradient term disappears after integration against a field change
preserving the corresponding moment. -/
theorem slipRemainder_zero (U : Space → Space) (h : Space → ℝ) (p γ : ℝ)
    (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (curl : fieldCurl B x = 0) (div : fieldDiv B x = 0) :
    slipRemainder V B U h p γ 0 x =
      (‖U x‖ ^ 2 + 2 * ⟪U x, frozen V B x⟫) +
      2 * ⟪U x, gradient (fun y => ⟪B y, V y⟫) x⟫ +
      γ * p * (h x ^ 2 - 2 * h x * fieldDiv V x) := by
  have a : fderiv ℝ V x (B x) =
      frozen V B x + fderiv ℝ B x (V x) + fieldDiv V x • B x :=
    sub_eq_iff_eq_add.mp (transport_eq dv db div)
  simp only [slipRemainder, zero_smul, add_zero, slipDiv, zero_mul, pathJac_zero, div_one,
    slipThermal_zero, contraction_gradient db dv curl, a, inner_add_left, inner_add_right,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (U x) (frozen V B x), real_inner_comm (U x) (fderiv ℝ B x (V x)),
    real_inner_comm (fderiv ℝ V x (U x)) (B x)]
  ring

/-- Joint continuity of the normalized difference for continuous relative
rates, with no space or time derivatives of the rates required. -/
theorem slipRemainder_cont {D : Set Space} {S : Set ℝ}
    {u : ℝ → Space → Space} {m : ℝ → Space → ℝ}
    (cv : ContDiff ℝ 2 V) (cb : ContinuousOn B D)
    (cu : ContinuousOn (Function.uncurry u) (S ×ˢ D))
    (cm : ContinuousOn (Function.uncurry m) (S ×ˢ D))
    (p : ℝ) {γ : ℝ} (hg : 1 < γ)
    (pj : ∀ r ∈ S, ∀ x ∈ D, 0 < pathJac V r x)
    (pm : ∀ r ∈ S, ∀ x ∈ D, 0 < 1 + r * m r x) :
    ContinuousOn (fun y : ℝ × Space => slipRemainder V B (u y.1) (m y.1) p γ y.1 y.2)
      (S ×ˢ D) := by
  have cd := cv.continuous_fderiv (by norm_num)
  have ce : Continuous (Function.uncurry (jacRest V)) :=
    (((jacSecond_cont cv).comp continuous_snd).div_const 2).add
      (continuous_fst.mul (material_det.continuous.comp (cd.comp continuous_snd)))
  have c : Continuous (Function.uncurry (slipDiv V)) :=
    ((div_smooth cv).continuous.comp continuous_snd).add (continuous_fst.mul ce)
  have b : ContinuousOn (fun y : ℝ × Space => B y.2) (S ×ˢ D) :=
    cb.comp continuous_snd.continuousOn (fun _ h => h.2)
  have a := (cd.comp continuous_snd).continuousOn (s := S ×ˢ D)
  have w := cu.add (continuous_fst.continuousOn.smul (a.clm_apply cu))
  have k := ((a.clm_apply b).inner (𝕜 := ℝ) w).add (b.inner (a.clm_apply cu))
  have n := (w.norm.pow 2).add
    (continuousOn_const (c := (2 : ℝ)) |>.mul (k.sub (c.continuousOn.mul (b.inner cu))))
  have z := n.div (pathJac_smooth cv).continuous.continuousOn
    (fun _ hy => (pj _ hy.1 _ hy.2).ne')
  exact z.add (slipThermal_cont p hg continuous_fst.continuousOn c.continuousOn cm
    (fun y hy => (slipDiv_eq V y.1 y.2) ▸ pj _ hy.1 _ hy.2) (fun _ hy => pm _ hy.1 _ hy.2))

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

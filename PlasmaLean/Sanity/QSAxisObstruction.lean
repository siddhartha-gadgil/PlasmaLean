/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSAxisObstruction
public import PlasmaLean.Sanity.QSRankIdentity

/-!
# Sanity instance for the axis obstruction

The hypotheses of `QSRank.hessian_rank_le_one` can all be met, so the theorem is not vacuous.
Take the axisymmetric poloidal vacuum field `B = (−x, −y, 2z)` (no toroidal component), the
rotation generator `K = ∂_φ = (−y, x, 0)`, `ψ₀ = (x² + y²) z` (so `B × K = −∇ψ₀`), the generator
`ξ = (ψ₀ − 1) K`, which vanishes on the surface `ψ₀ = 1`, and `ψ = ψ₀²/2 − ψ₀`. Then
`B × ξ = −∇ψ` on `{x² + y² > 0}`, `ξ ∥ K`, and `(1, 0, 1)` is a critical point of `ψ` with
`K × B = (2, 0, 1) ≠ 0` (`instance_hypotheses`). The theorem gives a Hessian of rank at most one
there (`instance_hessian`): the critical set is the surface `ψ₀ = 1`, not a Morse–Bott axis.
-/

open scoped RealInnerProductSpace
open InnerProductSpace WithLp

@[expose] public section
noncomputable section

namespace PlasmaLean.Sanity.QSAxisObstruction

open PlasmaLean.Fields PlasmaLean.Fields.QSRank PlasmaLean.Sanity.QSRankIdentity

/-- The poloidal axisymmetric vacuum field `(−x, −y, 2z)`. -/
def Bp : Space → Space := diagField ![-1, -1, 2]

/-- `ψ₀ = (x² + y²) z`. -/
def psi0 (x : Space) : ℝ := (x 0 ^ 2 + x 1 ^ 2) * x 2

/-- `ψ = ψ₀²/2 − ψ₀`. -/
def psiI (x : Space) : ℝ := psi0 x ^ 2 / 2 - psi0 x

/-- The generator `ξ = (ψ₀ − 1) K`, `K = ∂_φ`. -/
def xiI (x : Space) : Space := (psi0 x - 1) • rotGen x

/-- The region off the rotation axis. -/
def T0 : Set Space := {x | 0 < x 0 ^ 2 + x 1 ^ 2}

/-- The point `(1, 0, 1)`. -/
def x0 : Space := toLp 2 ![1, 0, 1]

theorem T0_isOpen : IsOpen T0 :=
  isOpen_lt continuous_const (by fun_prop)

theorem hasFDerivAt_psi0 (x : Space) :
    HasFDerivAt psi0 ((x 2 * (2 * x 0)) • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
      (x 2 * (2 * x 1)) • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) +
      (x 0 ^ 2 + x 1 ^ 2) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have h0 := ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have h1 := ((EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have h2 := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h : HasFDerivAt (fun y : Space => ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) y ^ 2 +
      (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) y ^ 2) * (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ) y)
      _ x := (h0.fun_add h1).fun_mul h2
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem hasGradientAt_psiI (x : Space) :
    HasGradientAt psiI (toLp 2 ![(psi0 x - 1) * (2 * x 0 * x 2),
      (psi0 x - 1) * (2 * x 1 * x 2), (psi0 x - 1) * (x 0 ^ 2 + x 1 ^ 2)]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun y => psi0 y ^ 2 * (1 / 2) - psi0 y) _ x :=
    (((hasFDerivAt_psi0 x).pow 2).mul_const (1 / 2)).sub (hasFDerivAt_psi0 x)
  have hf : (fun y => psi0 y ^ 2 * (1 / 2) - psi0 y) = psiI := by
    funext y; simp [psiI]; ring
  rw [hf] at h
  refine h.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_three, psi0]
  ring

theorem gradient_psiI (x : Space) :
    gradient psiI x = toLp 2 ![(psi0 x - 1) * (2 * x 0 * x 2),
      (psi0 x - 1) * (2 * x 1 * x 2), (psi0 x - 1) * (x 0 ^ 2 + x 1 ^ 2)] :=
  (hasGradientAt_psiI x).gradient

theorem psi0_differentiable : Differentiable ℝ psi0 :=
  fun x => (hasFDerivAt_psi0 x).differentiableAt

/-- `B × ξ = −∇ψ` everywhere. -/
theorem cross_eq (y : Space) : cross (Bp y) (xiI y) = -gradient psiI y := by
  obtain ⟨r0, r1, r2⟩ := rotGen_coords y
  rw [gradient_psiI]
  ext i
  fin_cases i <;>
    simp [Bp, xiI, diagField_apply, cross, crossProduct, r0, r1, r2, psi0,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- `ξ ∥ K`. -/
theorem xi_parallel (y : Space) : cross (xiI y) (rotGen y) = 0 := by
  rw [xiI, cross_smul_l, cross_self', smul_zero]

/-- All hypotheses of `QSRank.hessian_rank_le_one` hold at `(1, 0, 1)`. -/
theorem instance_hypotheses :
    x0 ∈ T0 ∧ gradient psiI x0 = 0 ∧ cross (rotGen x0) (Bp x0) ≠ 0 := by
  refine ⟨by simp [T0, x0], ?_, ?_⟩
  · rw [gradient_psiI]
    ext i; fin_cases i <;> simp [x0, psi0]
  · intro h
    have h0 : cross (rotGen x0) (Bp x0) 0 = 0 := by rw [h]; rfl
    obtain ⟨_, r1, r2⟩ := rotGen_coords x0
    rw [QSLinear.cross_apply_zero, r1, r2] at h0
    simp [Bp, diagField_apply, x0] at h0

/-- **The instance.** The Hessian of `ψ` at the critical point `(1, 0, 1)` has rank at most
one, by `QSRank.hessian_rank_le_one`, whose hypotheses all hold here. -/
theorem instance_hessian (v w : Space) :
    cross (fderiv ℝ (gradient psiI) x0 v) (fderiv ℝ (gradient psiI) x0 w) = 0 := by
  obtain ⟨hx, hcrit, hN⟩ := instance_hypotheses
  refine hessian_rank_le_one (K := rotGen) (ξ := xiI) (B := Bp) T0_isOpen
    (fun y _ => cross_eq y) (fun y _ => xi_parallel y) (fun y hy => rotGen_ne_zero hy)
    (fun y _ => (diagCLM _).differentiableAt) (fun y _ => ?_)
    (fun y _ => rotGen_differentiableAt y) hx hcrit hN v w
  exact ((psi0_differentiable y).sub_const 1).smul (rotGen_differentiableAt y)

end PlasmaLean.Sanity.QSAxisObstruction

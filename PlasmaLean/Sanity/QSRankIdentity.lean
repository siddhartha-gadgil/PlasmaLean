/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSRankIdentity

/-!
# Sanity checks for the rank identity of weak quasisymmetry

The diagonal linear field `B(x) = (a₀ x₀, a₁ x₁, a₂ x₂)` is a vacuum field when
`a₀ + a₁ + a₂ = 0`. For it `q`, `p`, `w` are diagonal quadratic forms with coefficients
`aᵢ²`, `2aᵢ³`, `4aᵢ⁴`, and

`R(B)(x) = 64 (a₀a₁a₂)² x₀x₁x₂ (a₁ − a₀)(a₂ − a₀)(a₂ − a₁)` (`rankForm_diag`).

* degenerate / symmetric case: for the axisymmetric field `a = (1, 1, −2)` the rank form
  vanishes identically (`rankForm_axisymmetric`), as the rank identity requires of a field with
  a rotational symmetry;
* counterexample: for `a = (1, 2, −3)`, `R(B)(1, 1, 1) = 46080` (`rankForm_witness`), so this
  vacuum field is weakly quasisymmetric on no open set containing `(1, 1, 1)`, for any generator
  and any `C²` potential (`not_weakQS_witness`);
* the field is a genuine vacuum field (`diag_fieldDiv`, `diag_fieldCurl`);
* quantitative: every vector field `ξ` with `‖ξ(1, 1, 1)‖ = 1` has one of the defects `ξ q`,
  `ξ p`, `ξ w` at least `1/2` there (`witness_defect_ge_half`), so no unit generator is even
  approximately quasisymmetric at that point.
-/

open scoped RealInnerProductSpace
open InnerProductSpace WithLp

@[expose] public section
noncomputable section

namespace PlasmaLean.Sanity.QSRankIdentity

open PlasmaLean.Fields PlasmaLean.Fields.QSRank PlasmaLean.Vacuum

/-- The diagonal linear field `x ↦ (a₀ x₀, a₁ x₁, a₂ x₂)` as a linear map. -/
def diagLin (a : Fin 3 → ℝ) : Space →ₗ[ℝ] Space where
  toFun x := toLp 2 (fun i => a i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

/-- The diagonal linear field as a continuous linear map. -/
def diagCLM (a : Fin 3 → ℝ) : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap (diagLin a)

/-- The diagonal linear field. -/
def diagField (a : Fin 3 → ℝ) : Space → Space := diagCLM a

theorem diagField_apply (a : Fin 3 → ℝ) (x : Space) (i : Fin 3) :
    diagField a x i = a i * x i := rfl

/-- A diagonal quadratic form `x ↦ ∑ cᵢ xᵢ²`. -/
def diagQuad (c : Fin 3 → ℝ) (x : Space) : ℝ := ∑ i, c i * x i ^ 2

theorem hasGradientAt_diagQuad (c : Fin 3 → ℝ) (x : Space) :
    HasGradientAt (diagQuad c) (toLp 2 (fun i => 2 * c i * x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (diagQuad c)
      (∑ i : Fin 3, (c i * (2 * x i)) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)) x := by
    unfold diagQuad
    apply HasFDerivAt.fun_sum
    intro i _
    have := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using this.const_mul (c i)
  convert h using 1
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem gradient_diagQuad (c : Fin 3 → ℝ) (x : Space) :
    gradient (diagQuad c) x = toLp 2 (fun i => 2 * c i * x i) :=
  (hasGradientAt_diagQuad c x).gradient

theorem along_diagQuad (a c : Fin 3 → ℝ) :
    along (diagField a) (diagQuad c) = diagQuad (fun i => 2 * c i * a i) := by
  funext x
  rw [along_eq_inner, gradient_diagQuad]
  simp [diagQuad, PiLp.inner_apply, Fin.sum_univ_three, diagField_apply]
  ring

theorem qB_diag (a : Fin 3 → ℝ) : qB (diagField a) = diagQuad (fun i => a i ^ 2) := by
  funext x
  rw [qB, EuclideanSpace.norm_sq_eq]
  simp [diagQuad, Fin.sum_univ_three, diagField_apply, mul_pow]

theorem pB_diag (a : Fin 3 → ℝ) : pB (diagField a) = diagQuad (fun i => 2 * a i ^ 3) := by
  rw [pB, qB_diag, along_diagQuad]
  congr 1; funext i; ring

theorem wB_diag (a : Fin 3 → ℝ) : wB (diagField a) = diagQuad (fun i => 4 * a i ^ 4) := by
  rw [wB, pB_diag, along_diagQuad]
  congr 1; funext i; ring

/-- **Closed form of the rank form for diagonal linear fields.** -/
theorem rankForm_diag (a : Fin 3 → ℝ) (x : Space) :
    rankForm (diagField a) x =
      64 * (a 0 * a 1 * a 2) ^ 2 * (x 0 * x 1 * x 2) *
        ((a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1)) := by
  rw [rankForm, qB_diag, pB_diag, wB_diag, gradient_diagQuad, gradient_diagQuad,
    gradient_diagQuad]
  simp [tripleDet, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem diag_hasFDerivAt (a : Fin 3 → ℝ) (x : Space) :
    HasFDerivAt (diagField a) (diagCLM a) x := (diagCLM a).hasFDerivAt

/-- The diagonal field is divergence-free exactly when its coefficients sum to zero. -/
theorem diag_fieldDiv (a : Fin 3 → ℝ) (x : Space) :
    fieldDiv (diagField a) x = a 0 + a 1 + a 2 := by
  rw [fieldDiv, (diag_hasFDerivAt a x).fderiv, divOp]
  simp [Fin.sum_univ_three, diagCLM, diagLin, coordVec]

/-- The diagonal field is curl-free. -/
theorem diag_fieldCurl (a : Fin 3 → ℝ) (x : Space) : fieldCurl (diagField a) x = 0 := by
  rw [fieldCurl, (diag_hasFDerivAt a x).fderiv, curlOp]
  ext i
  fin_cases i <;> simp [diagCLM, diagLin, coordVec]

/-- The axisymmetric diagonal vacuum field `(x₀, x₁, −2x₂)`. -/
def axiCoeff : Fin 3 → ℝ := ![1, 1, -2]

/-- **Symmetric case.** The rank form of the axisymmetric field vanishes identically. -/
theorem rankForm_axisymmetric (x : Space) : rankForm (diagField axiCoeff) x = 0 := by
  rw [rankForm_diag]
  simp [axiCoeff]

/-- The non-axisymmetric diagonal vacuum field `(x₀, 2x₁, −3x₂)`. -/
def witnessCoeff : Fin 3 → ℝ := ![1, 2, -3]

/-- The point `(1, 1, 1)`. -/
def onePoint : Space := toLp 2 ![1, 1, 1]

theorem witness_vacuum (x : Space) :
    fieldDiv (diagField witnessCoeff) x = 0 ∧ fieldCurl (diagField witnessCoeff) x = 0 := by
  refine ⟨?_, diag_fieldCurl _ x⟩
  rw [diag_fieldDiv]
  simp [witnessCoeff]
  norm_num

/-- **Counterexample value.** `R(B)(1, 1, 1) = 46080` for `B = (x₀, 2x₁, −3x₂)`. -/
theorem rankForm_witness : rankForm (diagField witnessCoeff) onePoint = 46080 := by
  rw [rankForm_diag]
  simp [witnessCoeff, onePoint]
  norm_num

/-- **The non-axisymmetric linear vacuum field is not weakly quasisymmetric near `(1, 1, 1)`**,
for any generator `ξ`, any `C²` potential `ψ` and any open set `T` containing the point. -/
theorem not_weakQS_witness {ξ : Space → Space} {ψ : Space → ℝ} {T : Set Space}
    (hT : IsOpen T) (hx : onePoint ∈ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ¬ WeakQS (diagField witnessCoeff) ξ ψ T := by
  refine not_weakQS_of_rankForm_ne_zero (by rw [rankForm_witness]; norm_num) hT hx ?_
    (fun x _ => (witness_vacuum x).1) hψ
  exact (diagCLM witnessCoeff).contDiff.contDiffOn

private theorem norm_le_of_sq {v : Space} {C : ℝ} (hC : 0 ≤ C)
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ C ^ 2) : ‖v‖ ≤ C := by
  rw [← sq_le_sq₀ (norm_nonneg _) hC, EuclideanSpace.norm_sq_eq]
  simpa [Fin.sum_univ_three] using h

theorem rankWeight_witness_le : rankWeight (diagField witnessCoeff) onePoint ≤ 90173 := by
  have hq : ‖gradient (qB (diagField witnessCoeff)) onePoint‖ ≤ 20 := by
    rw [qB_diag, gradient_diagQuad]
    exact norm_le_of_sq (by norm_num) (by simp [witnessCoeff, onePoint]; norm_num)
  have hp : ‖gradient (pB (diagField witnessCoeff)) onePoint‖ ≤ 113 := by
    rw [pB_diag, gradient_diagQuad]
    exact norm_le_of_sq (by norm_num) (by simp [witnessCoeff, onePoint]; norm_num)
  have hw : ‖gradient (wB (diagField witnessCoeff)) onePoint‖ ≤ 661 := by
    rw [wB_diag, gradient_diagQuad]
    exact norm_le_of_sq (by norm_num) (by simp [witnessCoeff, onePoint]; norm_num)
  have n1 := norm_nonneg (gradient (qB (diagField witnessCoeff)) onePoint)
  have n2 := norm_nonneg (gradient (pB (diagField witnessCoeff)) onePoint)
  have n3 := norm_nonneg (gradient (wB (diagField witnessCoeff)) onePoint)
  rw [rankWeight]
  nlinarith [mul_le_mul hp hw n3 (by norm_num), mul_le_mul hw hq n1 (by norm_num),
    mul_le_mul hq hp n2 (by norm_num)]

/-- **Quantitative witness.** For `B = (x₀, 2x₁, −3x₂)` and every vector field `ξ` of unit size
at `(1, 1, 1)`, one of the defects `ξ q`, `ξ p`, `ξ w` is at least `1/2` there. -/
theorem witness_defect_ge_half {ξ : Space → Space} (hξ : ‖ξ onePoint‖ = 1) :
    1 / 2 ≤ max (max |along ξ (qB (diagField witnessCoeff)) onePoint|
      |along ξ (pB (diagField witnessCoeff)) onePoint|)
      |along ξ (wB (diagField witnessCoeff)) onePoint| := by
  have h := abs_rankForm_mul_norm_le_max (diagField witnessCoeff) ξ onePoint
  rw [rankForm_witness, hξ] at h
  have hW := rankWeight_witness_le
  have hM : 0 ≤ max (max |along ξ (qB (diagField witnessCoeff)) onePoint|
      |along ξ (pB (diagField witnessCoeff)) onePoint|)
      |along ξ (wB (diagField witnessCoeff)) onePoint| :=
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hG : 0 ≤ rankWeight (diagField witnessCoeff) onePoint := by
    rw [rankWeight]; positivity
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_left hW hM]

end PlasmaLean.Sanity.QSRankIdentity

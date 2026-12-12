/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConeBridge
public import PlasmaLean.Theory.Fields.RankLinearization
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The linearized rank form of polynomial fields (note §13)

Part of Q-40 (N-219).
-/

open Set Metric Filter Topology InnerProductSpace MvPolynomial
open scoped RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank Matrix

/-! ## Generic polynomial calculus over a coefficient ring -/

section Generic

variable {R : Type*} [CommRing R]

/-- `∇F`. -/
def gradR (F : MvPolynomial (Fin 3) R) : Fin 3 → MvPolynomial (Fin 3) R := fun i => pderiv i F

/-- `S ∇F − e F x`, the gradient of `‖x‖^(−e) F` times `‖x‖^(e+2)`. -/
def hgradR (e : ℕ) (F : MvPolynomial (Fin 3) R) : Fin 3 → MvPolynomial (Fin 3) R :=
  normSq (Fin 3) R • gradR F - ((e : MvPolynomial (Fin 3) R) * F) • fun i => X i

/-- `q = V · V`. -/
def qV (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R := V ⬝ᵥ V
/-- `p = V · ∇q` (numerator). -/
def pV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  V ⬝ᵥ hgradR (2 * e) (qV V)
/-- `w = V · ∇p` (numerator). -/
def wV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  V ⬝ᵥ hgradR (3 * e + 2) (pV e V)
/-- `∇q · (∇p × ∇w)` (numerator). -/
def detV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  hgradR (2 * e) (qV V) ⬝ᵥ hgradR (3 * e + 2) (pV e V) ⨯₃ hgradR (4 * e + 4) (wV e V)

variable {R' : Type*} [CommRing R'] (φ : R →+* R')

theorem map_gradR (F : MvPolynomial (Fin 3) R) :
    (fun i => map φ (gradR F i)) = gradR (map φ F) := by
  funext i; simp [gradR, pderiv_map]

theorem map_hgradR (e : ℕ) (F : MvPolynomial (Fin 3) R) :
    (fun i => map φ (hgradR e F i)) = hgradR e (map φ F) := by
  funext i
  simp [hgradR, gradR, pderiv_map, normSq_def]

theorem map_dot (U V : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (U ⬝ᵥ V) = (fun i => map φ (U i)) ⬝ᵥ fun i => map φ (V i) := by
  simp [dotProduct, map_sum]

theorem map_qV (V : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (qV V) = qV fun i => map φ (V i) := by
  rw [qV, map_dot, qV]

theorem map_pV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (pV e V) = pV e fun i => map φ (V i) := by
  rw [pV, map_dot, map_hgradR, map_qV, pV]

theorem map_wV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (wV e V) = wV e fun i => map φ (V i) := by
  rw [wV, map_dot, map_hgradR, map_pV, wV]

theorem map_cross (U V : Fin 3 → MvPolynomial (Fin 3) R) :
    (fun i => map φ ((U ⨯₃ V) i)) = (fun i => map φ (U i)) ⨯₃ fun i => map φ (V i) := by
  funext i; fin_cases i <;> simp [cross_apply]

theorem map_detV (e : ℕ) (V : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (detV e V) = detV e fun i => map φ (V i) := by
  rw [detV, map_dot, map_cross, map_hgradR, map_hgradR, map_hgradR, map_qV, map_pV, map_wV, detV]

end Generic

/-! ## Fields `‖y‖^(−e) V(y)` -/

section Field

theorem hgradR_eq (e : ℕ) (F : Poly) : hgradR e F = hgrad e F := rfl

/-- The field `‖y‖^(−e) V(y)` of a polynomial vector `V`. -/
def BV (e : ℕ) (V : Fin 3 → Poly) (y : Space) : Space := ‖y‖ ^ (-(e : ℝ)) • evv y V

theorem along_BV (e : ℕ) (V : Fin 3 → Poly) {f : Space → ℝ} {a : ℕ} {F : Poly}
    (hf : ∀ y, y ≠ 0 → f y = ‖y‖ ^ (-(a : ℝ)) * eval y F) {y : Space} (hy : y ≠ 0) :
    along (BV e V) f y = ‖y‖ ^ (-((e + a + 2 : ℕ) : ℝ)) * eval y (V ⬝ᵥ hgradR a F) := by
  rw [along_eq_inner, gradient_of_eq hf hy, BV, inner_smul_left, inner_smul_right, inner_evv,
    RCLike.conj_to_real, ← mul_assoc, rpow_mul_rpow_norm hy, hgradR_eq]
  congr 2
  push_cast; ring

theorem qB_BV (e : ℕ) (V : Fin 3 → Poly) {y : Space} (hy : y ≠ 0) :
    qB (BV e V) y = ‖y‖ ^ (-((2 * e : ℕ) : ℝ)) * eval y (qV V) := by
  rw [qB, ← real_inner_self_eq_norm_sq, BV, inner_smul_left, inner_smul_right, inner_evv,
    RCLike.conj_to_real, ← mul_assoc, rpow_mul_rpow_norm hy]
  congr 2
  push_cast; ring

theorem pB_BV (e : ℕ) (V : Fin 3 → Poly) {y : Space} (hy : y ≠ 0) :
    pB (BV e V) y = ‖y‖ ^ (-((3 * e + 2 : ℕ) : ℝ)) * eval y (pV e V) := by
  rw [pB, along_BV e V (fun z hz => qB_BV e V hz) hy, pV]
  congr 3; push_cast; ring

theorem wB_BV (e : ℕ) (V : Fin 3 → Poly) {y : Space} (hy : y ≠ 0) :
    wB (BV e V) y = ‖y‖ ^ (-((4 * e + 4 : ℕ) : ℝ)) * eval y (wV e V) := by
  rw [wB, along_BV e V (fun z hz => pB_BV e V hz) hy, wV]
  congr 3; push_cast; ring

/-- **The rank form of `‖y‖^(−e) V(y)`** is a power of `‖x‖` times the polynomial `detV e V`. -/
theorem rankForm_BV (e : ℕ) (V : Fin 3 → Poly) {x : Space} (hx : x ≠ 0) :
    rankForm (BV e V) x = ‖x‖ ^ (-((2 * e : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((3 * e + 2 : ℕ) : ℝ) - 2) *
      ‖x‖ ^ (-((4 * e + 4 : ℕ) : ℝ) - 2) * eval x (detV e V) := by
  rw [rankForm, gradient_of_eq (fun z hz => qB_BV e V hz) hx,
    gradient_of_eq (fun z hz => pB_BV e V hz) hx, gradient_of_eq (fun z hz => wB_BV e V hz) hx,
    tripleDet_smul_smul_smul, tripleDet_evv, detV]
  rfl

end Field

/-! ## The linearization as the `τ`-coefficient of a symbolic determinant -/

section Param

/-- The symbolic family `V₀ + τ V₁`, with coefficients in `ℝ[τ]`. -/
def Vsym (V0 V1 : Fin 3 → Poly) : Fin 3 → MvPolynomial (Fin 3) (Polynomial ℝ) := fun i =>
  MvPolynomial.map Polynomial.C (V0 i) +
    MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (V1 i)

theorem map_eval_Vsym (V0 V1 : Fin 3 → Poly) (τ : ℝ) :
    (fun i => MvPolynomial.map (Polynomial.evalRingHom τ) (Vsym V0 V1 i)) =
      fun i => V0 i + τ • V1 i := by
  have h : (Polynomial.evalRingHom τ).comp Polynomial.C = RingHom.id ℝ := by ext; simp
  funext i
  simp [Vsym, MvPolynomial.map_map, h, smul_eq_C_mul, MvPolynomial.map_id]

/-- The `τ`-linear part of a polynomial with coefficients in `ℝ[τ]`. -/
def lin1 (D : MvPolynomial (Fin 3) (Polynomial ℝ)) : Poly :=
  ∑ m ∈ D.support, monomial m ((D.coeff m).coeff 1)

theorem eval_lin1 (D : MvPolynomial (Fin 3) (Polynomial ℝ)) (x : Fin 3 → ℝ) :
    eval x (lin1 D) = (eval (fun i => Polynomial.C (x i)) D).coeff 1 := by
  rw [lin1, map_sum, eval_eq', ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (∏ i, Polynomial.C (x i) ^ m i) = Polynomial.C (∏ i, x i ^ m i) := by
    simp [map_prod, map_pow]
  rw [this, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, eval_monomial, Finsupp.prod_fintype]
  simp

theorem eval_map_evalRingHom (D : MvPolynomial (Fin 3) (Polynomial ℝ)) (x : Fin 3 → ℝ) (τ : ℝ) :
    eval x (MvPolynomial.map (Polynomial.evalRingHom τ) D) =
      (eval (fun i => Polynomial.C (x i)) D).eval τ := by
  rw [eval_map, ← Polynomial.coe_evalRingHom, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  simp

theorem BV_add_smul (e : ℕ) (V0 V1 : Fin 3 → Poly) (τ : ℝ) :
    (fun y => BV e V0 y + τ • BV e V1 y) = BV e fun i => V0 i + τ • V1 i := by
  funext y
  ext i
  simp [BV, smul_eq_C_mul]
  ring

/-- **The linearized rank form of `‖y‖^(−e) V(y)`** in the direction `‖y‖^(−e) V₁(y)` is the same
power of `‖x‖` as in `rankForm_BV` times the `τ`-linear part of the symbolic determinant. -/
theorem rankLin_BV (e : ℕ) (V0 V1 : Fin 3 → Poly) {x : Space} (hx : x ≠ 0) :
    rankLin (BV e V0) (BV e V1) x =
      ‖x‖ ^ (-((2 * e : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((3 * e + 2 : ℕ) : ℝ) - 2) *
        ‖x‖ ^ (-((4 * e + 4 : ℕ) : ℝ) - 2) * eval x (lin1 (detV e (Vsym V0 V1))) := by
  set P := eval (fun i => Polynomial.C (x i)) (detV e (Vsym V0 V1))
  have hfun : (fun τ : ℝ => rankForm (fun y => BV e V0 y + τ • BV e V1 y) x) = fun τ =>
      ‖x‖ ^ (-((2 * e : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((3 * e + 2 : ℕ) : ℝ) - 2) *
        ‖x‖ ^ (-((4 * e + 4 : ℕ) : ℝ) - 2) * P.eval τ := by
    funext τ
    rw [BV_add_smul, rankForm_BV e _ hx, ← map_eval_Vsym, ← map_detV, eval_map_evalRingHom]
  rw [rankLin, hfun, deriv_const_mul _ (Polynomial.differentiableAt _), Polynomial.deriv,
    eval_lin1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp [P]

end Param

end PlasmaLean.Fields.NullCone

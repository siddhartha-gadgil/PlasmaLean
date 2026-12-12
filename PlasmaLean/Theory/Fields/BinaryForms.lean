/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ConeRestriction
public import PlasmaLean.Theory.Fields.NullConeLeading

/-!
# The binary form of the leading multipole (note §12)

Part of Q-40 (N-219). For the leading harmonic polynomial `H` of degree `L`, restrict to the null
conic through `N(t) = (t, (1 − t²)/2, i(1 + t²)/2)`: `P(t) = H(N(t))`, `g(t) = G(N(t))`.

* `derivative_onN`: the chain rule `d/dt F(N(t)) = Σ ∂ᵢF(N(t)) Nᵢ'(t)`.
* `fourteen`: **(14)** `(2L−1) g = (2L−1) P'² − 2L P P''`, from the frame `(N, N', N'')`
  (Gram matrix `[[0,0,−1],[0,1,0],[−1,0,0]]`), Euler's relation and `ΔH = 0`.
* `odeW_eq_zero`: **the logarithmic form of (13)**, `L P g' = 2(L−1) g P'`, from
  `cone_cross_eq_zero`: `N × Θ(N) = 0` and `N · N' = 0` force `Θ(N) · N' = 0`, which is this
  polynomial at every `t` with `P(t) ≠ 0`; `P ≠ 0` by injectivity on the cone.
-/

open MvPolynomial Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open Matrix

local notation "d" => Polynomial.derivative

/-- `N(t)` as a vector of complex polynomials in `t`. -/
def Nt : Fin 3 → ℂ[X] :=
  ![Polynomial.X, Polynomial.C (1 / 2) * (1 - Polynomial.X ^ 2),
    Polynomial.C (Complex.I / 2) * (1 + Polynomial.X ^ 2)]

/-- `F(N(t))`. -/
abbrev onN (F : Poly) : ℂ[X] := MvPolynomial.aeval Nt F

/-- **Chain rule.** `d/dt F(N(t)) = Σᵢ ∂ᵢF(N(t)) Nᵢ'(t)`. -/
theorem derivative_onN (F : Poly) :
    d (onN F) = ∑ i, onN (pderiv i F) * d (Nt i) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [onN, Polynomial.algebraMap_apply]
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [onN, map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, pderiv_X, map_add] at hp ⊢
    rw [hp, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring

theorem eval_onN (F : Poly) (t : ℂ) : (onN F).eval t = MvPolynomial.aeval (Nc t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [onN, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [onN, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    congr 1
    fin_cases i <;> simp [Nt, Nc] <;> ring

theorem CI_sq : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
  rw [← Polynomial.C_pow, Complex.I_sq, Polynomial.C_neg, Polynomial.C_1]

theorem dNt0 : d (Nt 0) = 1 := by simp [Nt]
theorem dNt1 : d (Nt 1) = -Polynomial.X := by
  have h2 : (1 : ℂ[X]) + 1 = Polynomial.C 2 := by rw [map_ofNat]; norm_num
  simp only [Nt, one_div, Fin.isValue, cons_val_one, cons_val_zero, derivative_mul, derivative_C,
    zero_mul, derivative_sub, derivative_one, derivative_X_pow_succ, Nat.cast_one, map_add, map_one,
    pow_one, zero_sub, mul_neg, zero_add, neg_inj]
  rw [h2, ← mul_assoc, ← Polynomial.C_mul]; norm_num
theorem dNt2 : d (Nt 2) = Polynomial.C Complex.I * Polynomial.X := by
  have h2 : (1 : ℂ[X]) + 1 = Polynomial.C 2 := by rw [map_ofNat]; norm_num
  simp only [Nt, one_div, Fin.isValue, cons_val, derivative_mul, derivative_C, zero_mul,
    derivative_one, derivative_X_pow_succ, Nat.cast_one, map_add, map_one, pow_one,
    zero_add]
  rw [h2, ← mul_assoc, ← Polynomial.C_mul]; congr 2; ring

section Fourteen

variable {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L) (hΔ : MvPolynomial.laplacian H = 0)

/-- `∇H(N(t))`. -/
abbrev vN (H : Poly) (i : Fin 3) : ℂ[X] := onN (pderiv i H)
/-- `∇²H(N(t))`. -/
abbrev MN (H : Poly) (i j : Fin 3) : ℂ[X] := onN (pderiv j (pderiv i H))

include hH in
theorem sum_Nt_vN : ∑ i, Nt i * vN H i = (L : ℂ[X]) * onN H := by
  have h := congrArg onN (euler_H hH)
  simp only [euler, Xv, grad, dotProduct, map_sum, map_mul, MvPolynomial.aeval_X, map_natCast]
    at h
  exact h

include hH in
theorem sum_Nt_MN (i : Fin 3) : ∑ j, Nt j * MN H i j = ((L : ℂ[X]) - 1) * vN H i := by
  have h := congrArg onN (euler_gradH hH i)
  simp only [euler, Xv, grad, dotProduct, map_sum, map_mul, MvPolynomial.aeval_X, map_sub,
    map_natCast, map_one] at h
  exact h

theorem MN_symm (i j : Fin 3) : MN H i j = MN H j i := by
  simp only [MN, pderiv_comm]

include hΔ in
theorem trace_MN : ∑ i, MN H i i = 0 := by
  have h := congrArg onN hΔ
  simp only [laplacian_apply, map_sum, map_zero] at h
  exact h

theorem derivative_onN_H : d (onN H) = ∑ i, vN H i * d (Nt i) := derivative_onN H

theorem derivative_vN (i : Fin 3) : d (vN H i) = ∑ j, MN H i j * d (Nt j) :=
  derivative_onN (pderiv i H)

theorem onN_Gp : onN (Gp H) = ∑ i, vN H i ^ 2 := by
  simp [Gp, grad, dotProduct, sq]

include hH hΔ in
/-- **Equation (14).** `(2L−1) G(N(t)) = (2L−1) P'² − 2L P P''` for `P(t) = H(N(t))`. -/
theorem fourteen :
    (2 * (L : ℂ[X]) - 1) * onN (Gp H) =
      (2 * (L : ℂ[X]) - 1) * (d (onN H)) ^ 2 - 2 * (L : ℂ[X]) * onN H * d (d (onN H)) := by
  have ha := sum_Nt_vN hH
  have hd := sum_Nt_MN hH
  have htr := trace_MN hΔ
  have hP2 : d (d (onN H)) = ∑ i, (∑ j, MN H i j * d (Nt j)) * d (Nt i) +
      ∑ i, vN H i * d (d (Nt i)) := by
    rw [derivative_onN_H, map_sum]
    simp only [Polynomial.derivative_mul, derivative_vN, Finset.sum_add_distrib]
  rw [onN_Gp, hP2, derivative_onN_H]
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hc2 : Polynomial.C (1 / 2 : ℂ) * 2 = (1 : ℂ[X]) := by
    rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num
  have hCI2 : Polynomial.C (Complex.I / 2) = Polynomial.C Complex.I * Polynomial.C (1 / 2 : ℂ) := by
    rw [← Polynomial.C_mul]; ring_nf
  simp only [Fin.sum_univ_three] at ha hd0 hd1 hd2 htr ⊢
  rw [MN_symm (H := H) 1 0, MN_symm (H := H) 2 0, MN_symm (H := H) 2 1] at *
  simp only [dNt0, dNt1, dNt2, Polynomial.derivative_one, Polynomial.derivative_neg,
    Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, mul_one] at *
  simp only [Nt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hCI2] at ha hd0 hd1 hd2
  set X := (Polynomial.X : ℂ[X])
  set CI := Polynomial.C Complex.I
  set c2 := Polynomial.C (1 / 2 : ℂ)
  set P := onN H
  set Lc := (L : ℂ[X])
  set v0 := vN H 0
  set v1 := vN H 1
  set v2 := vN H 2
  set M11 := MN H 1 1
  set M12 := MN H 1 2
  set M22 := MN H 2 2
  linear_combination 2 * Lc * P * htr + 4 * Lc * P * (-hd1 + CI * hd2) -
    2 * (2 * Lc - 1) * (-v1 + CI * v2) * ha +
    (2 * X ^ 2 * c2 - X ^ 2 + 2 * c2) * (-2 * Lc * M22 * P + 2 * Lc * v2 ^ 2 - v2 ^ 2) * CI_sq +
    (4 * CI * Lc * M12 * P * X ^ 2 - 4 * CI * Lc * X ^ 2 * v1 * v2 + 2 * CI * X ^ 2 * v1 * v2 -
      2 * Lc * M11 * P * X ^ 2 + 2 * Lc * M11 * P + 2 * Lc * M22 * P * X ^ 2 + 2 * Lc * M22 * P +
      2 * Lc * X ^ 2 * v1 ^ 2 - 2 * Lc * X ^ 2 * v2 ^ 2 - 2 * Lc * v1 ^ 2 - 2 * Lc * v2 ^ 2 -
      X ^ 2 * v1 ^ 2 + X ^ 2 * v2 ^ 2 + v1 ^ 2 + v2 ^ 2) * hc2

end Fourteen

/-! ## The differential equation from (13) -/

theorem eval_dNt (t : ℂ) : (fun i => (d (Nt i)).eval t) = ![1, -t, Complex.I * t] := by
  ext i; fin_cases i <;> simp [dNt0, dNt1, dNt2]

theorem Nc_dot_dN (t : ℂ) : Nc t ⬝ᵥ ![1, -t, Complex.I * t] = 0 := by
  simp only [Nc, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination t * (1 + t ^ 2) / 2 * Complex.I_sq

theorem Nc_ne_zero (t : ℂ) : Nc t ≠ 0 := by
  intro h
  have h1 : (1 - t ^ 2) / 2 = 0 := by simpa [Nc] using congrFun h 1
  have h2 : Complex.I * (1 + t ^ 2) / 2 = 0 := by simpa [Nc] using congrFun h 2
  have : (1 : ℂ) = 0 := by linear_combination h1 - Complex.I * h2 + (1 + t ^ 2) / 2 * Complex.I_sq
  exact one_ne_zero this

/-- `(z × w) × n = (z · n) w − (w · n) z`. -/
theorem cross_cross_left (z w n : Fin 3 → ℂ) :
    (z ⨯₃ w) ⨯₃ n = (z ⬝ᵥ n) • w - (w ⬝ᵥ n) • z := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem aeval_cross (z : Fin 3 → ℂ) (V : Fin 3 → Poly) :
    (fun i => MvPolynomial.aeval z ((Xv ⨯₃ V) i)) = z ⨯₃ fun i => MvPolynomial.aeval z (V i) := by
  ext i; fin_cases i <;> simp [cross_apply, Xv]

/-- The polynomial `L P g' − 2(L−1) g P'` of the logarithmic form of (13). -/
def odeW (L : ℕ) (H : Poly) : ℂ[X] :=
  (L : ℂ[X]) * onN H * d (onN (Gp H)) - 2 * ((L : ℂ[X]) - 1) * onN (Gp H) * d (onN H)

theorem eval_odeW (L : ℕ) (H : Poly) (t : ℂ) :
    (odeW L H).eval t = ![1, -t, Complex.I * t] ⬝ᵥ
      fun i => MvPolynomial.aeval (Nc t) (Theta L H i) := by
  rw [← eval_dNt]
  simp only [odeW, derivative_onN, Fin.sum_univ_three, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add,
    eval_onN, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Theta,
    dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad, map_sub,
    map_mul, map_natCast, map_ofNat, map_one]
  ring

/-- **The logarithmic form of (13).** If `Z = 0` for a nonzero harmonic homogeneous `H`, then
`L P g' = 2(L−1) g P'` for `P(t) = H(N(t))`, `g(t) = G(N(t))`. -/
theorem odeW_eq_zero {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L)
    (hΔ : MvPolynomial.laplacian H = 0) (hH0 : H ≠ 0) (hZ : Zp L H = 0) : odeW L H = 0 := by
  have hP : onN H ≠ 0 := by
    intro h0
    exact hH0 (eq_zero_of_Nc hH hΔ fun t => by rw [← eval_onN, h0, Polynomial.eval_zero])
  have hWP : odeW L H * onN H = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases ht : (onN H).eval t = 0
    · rw [ht, mul_zero]
    · have hz : ∑ i, Nc t i ^ 2 = 0 := by
        rw [Fin.sum_univ_three]; exact Nc_isotropic t
      have hHz : MvPolynomial.aeval (Nc t) H ≠ 0 := by rwa [← eval_onN]
      have hcr : Nc t ⨯₃ (fun i => MvPolynomial.aeval (Nc t) (Theta L H i)) = 0 := by
        rw [← aeval_cross]
        ext i
        exact cone_cross_eq_zero hZ hz hHz i
      have hcc := cross_cross_left (Nc t) (fun i => MvPolynomial.aeval (Nc t) (Theta L H i))
        ![1, -t, Complex.I * t]
      rw [hcr, Nc_dot_dN, zero_smul, zero_sub] at hcc
      simp only [map_zero, LinearMap.zero_apply] at hcc
      have hdot : (fun i => MvPolynomial.aeval (Nc t) (Theta L H i)) ⬝ᵥ
          ![1, -t, Complex.I * t] = 0 := by
        by_contra hne
        exact Nc_ne_zero t ((smul_eq_zero.mp (neg_eq_zero.mp hcc.symm)).resolve_left hne)
      rw [eval_odeW, dotProduct_comm, hdot, zero_mul]
  exact (mul_eq_zero.mp hWP).resolve_right hP

end PlasmaLean.Fields.NullCone

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConeAlgebra
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import Mathlib.Basic.Real.Basic

/-!
# The leading-multipole identity on the null cone: polynomials

Part of Q-40 (N-219), note §11. The atoms of `NullConeAlgebra` realised by polynomials in three
variables: for a homogeneous `H` of degree `L`,

  `S = x · x`, `G = ∇H · ∇H`, `K = ∇H · ∇G`, `M = ∇H · ∇K`,

with the frame `(x, ∇H, ∇G, ∇K, ∇M)` of formal gradients (`pderiv`).

* `grad_Q1p`, `grad_P1p`, `grad_W1p`: the chain rule, so that `aC, bC, cC` of `NullConeAlgebra`
  are the frame coefficients of `S ∇Q1 − (4L+4) Q1 x` and so on (`lc_aC_frame` …).
* `euler_H`, `euler_G`, `euler_K`, `euler_M`: Euler relations `x · ∇H = L H`,
  `x · ∇G = (2L−2) G`, `x · ∇K = (3L−4) K`, `x · ∇M = (4L−6) M`, from the commutation
  `[x · ∇, ∂ⱼ] = −∂ⱼ` (`euler_pderiv`), with ring coefficients (no case split at small `L`).
* `dot_V_*_poly`, `dot_x_*_poly`: the dot-product relations of `NullConeAlgebra` for these
  polynomials.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open MvPolynomial

/-- Real polynomials in three variables. -/
abbrev Poly := MvPolynomial (Fin 3) ℝ

@[simp] theorem pderiv_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n : Poly)) = 0 := by
  rw [← map_ofNat C n]; exact pderiv_C

@[simp] theorem pderiv_natCast' (i : Fin 3) (n : ℕ) : pderiv i (n : Poly) = 0 := by
  rw [← map_natCast C n]; exact pderiv_C

/-- The formal gradient. -/
def grad (F : Poly) : Fin 3 → Poly := fun i => pderiv i F

/-- The position vector `x`. -/
def Xv : Fin 3 → Poly := fun i => X i

/-- `S = x · x`. -/
def Sp : Poly := normSq (Fin 3) ℝ

/-- `G = ∇H · ∇H`. -/
def Gp (H : Poly) : Poly := grad H ⬝ᵥ grad H

/-- `K = ∇H · ∇G`. -/
def Kp (H : Poly) : Poly := grad H ⬝ᵥ grad (Gp H)

/-- `M = ∇H · ∇K`. -/
def Mp (H : Poly) : Poly := grad H ⬝ᵥ grad (Kp H)

/-- The frame `(x, ∇H, ∇G, ∇K, ∇M)`. -/
def frame (H : Poly) : Fin 5 → Fin 3 → Poly :=
  ![Xv, grad H, grad (Gp H), grad (Kp H), grad (Mp H)]

theorem grad_Sp : grad Sp = (2 : Poly) • Xv := by
  funext i; simp [grad, Sp, Xv, pderiv_normSq]

theorem Xv_dot_Xv : Xv ⬝ᵥ Xv = Sp := by
  simp [Xv, Sp, normSq_def, dotProduct, sq]

section Atoms

variable (L : ℕ) (H : Poly)

/-- `Q1` for the polynomial atoms. -/
abbrev Q1p : Poly := Q1 (L : Poly) H (Gp H) Sp
/-- `P1` for the polynomial atoms. -/
abbrev P1p : Poly := P1 (L : Poly) H (Gp H) (Kp H) Sp
/-- `W1` for the polynomial atoms. -/
abbrev W1p : Poly := W1 (L : Poly) H (Gp H) (Kp H) (Mp H) Sp

/-- Coefficient functions at the polynomial atoms. -/
abbrev at5 (f : Poly → Poly → Poly → Poly → Poly → Poly → Fin 5 → Poly) : Fin 5 → Poly :=
  f (L : Poly) H (Gp H) (Kp H) (Mp H) Sp

theorem grad_Q1p : grad (Q1p L H) = lc (at5 L H dQ1) (frame H) := by
  funext i
  simp [grad, lc, Fin.sum_univ_five, frame, Xv, Q1, dQ1, Sp, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_normSq]
  ring

theorem grad_P1p : grad (P1p L H) = lc (at5 L H dP1) (frame H) := by
  funext i
  simp [grad, lc, Fin.sum_univ_five, frame, Xv, P1, dP1, Sp, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_normSq]
  ring

theorem grad_W1p : grad (W1p L H) = lc (at5 L H dW1) (frame H) := by
  funext i
  simp [grad, lc, Fin.sum_univ_five, frame, Xv, W1, dW1, Sp, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_normSq]
  ring

/-- The homogeneous gradient `S ∇F − e F x`: `‖x‖^(e+2) ∇(‖x‖^(−e) F)`. -/
def hgrad (e : ℕ) (F : Poly) : Fin 3 → Poly := Sp • grad F - ((e : Poly) * F) • Xv

theorem lc_e0 (v : Fin 5 → Fin 3 → Poly) : lc ![1, 0, 0, 0, 0] v = v 0 := by
  simp [lc, Fin.sum_univ_five]

theorem lc_sub_smul (c d : Fin 5 → Poly) (s t : Poly) (v : Fin 5 → Fin 3 → Poly) :
    lc (s • c - t • d) v = s • lc c v - t • lc d v := by
  funext i
  simp [lc, Finset.sum_apply, Fin.sum_univ_five]
  ring

theorem hgrad_Q1p : hgrad (4 * L + 4) (Q1p L H) = lc (at5 L H aC) (frame H) := by
  unfold at5 aC
  rw [lc_sub_smul, lc_e0, hgrad, grad_Q1p]
  push_cast
  rfl

theorem hgrad_P1p : hgrad (6 * L + 7) (P1p L H) = lc (at5 L H bC) (frame H) := by
  unfold at5 bC
  rw [lc_sub_smul, lc_e0, hgrad, grad_P1p]
  push_cast
  rfl

theorem hgrad_W1p : hgrad (8 * L + 10) (W1p L H) = lc (at5 L H cC) (frame H) := by
  unfold at5 cC
  rw [lc_sub_smul, lc_e0, hgrad, grad_W1p]
  push_cast
  rfl

end Atoms

/-! ## Euler relations -/

/-- The Euler operator `x · ∇`. -/
def euler (F : Poly) : Poly := Xv ⬝ᵥ grad F

theorem euler_add (F G : Poly) : euler (F + G) = euler F + euler G := by
  simp [euler, grad, dotProduct, Fin.sum_univ_three]; ring

theorem euler_mul (F G : Poly) : euler (F * G) = euler F * G + F * euler G := by
  simp [euler, grad, dotProduct, Fin.sum_univ_three, Derivation.leibniz]; ring

theorem euler_dot (A B : Fin 3 → Poly) :
    euler (A ⬝ᵥ B) = (fun i => euler (A i)) ⬝ᵥ B + A ⬝ᵥ (fun i => euler (B i)) := by
  simp only [dotProduct, Fin.sum_univ_three, euler_add, euler_mul]; ring

/-- `[x · ∇, ∂ⱼ] = −∂ⱼ`. -/
theorem euler_pderiv (j : Fin 3) (F : Poly) :
    euler (pderiv j F) = pderiv j (euler F) - pderiv j F := by
  simp only [euler, Xv, grad, dotProduct, Fin.sum_univ_three, map_add, Derivation.leibniz,
    smul_eq_mul, pderiv_X]
  rw [pderiv_comm j 0, pderiv_comm j 1, pderiv_comm j 2]
  fin_cases j <;> simp <;> ring

theorem euler_pderiv_of {F c : Poly} (hF : euler F = c * F) (hc : ∀ i, pderiv i c = 0)
    (j : Fin 3) : euler (pderiv j F) = (c - 1) * pderiv j F := by
  rw [euler_pderiv, hF, Derivation.leibniz, hc]
  simp; ring

theorem euler_dot_of {A B : Fin 3 → Poly} {a b : Poly} (hA : ∀ i, euler (A i) = a * A i)
    (hB : ∀ i, euler (B i) = b * B i) : euler (A ⬝ᵥ B) = (a + b) * (A ⬝ᵥ B) := by
  rw [euler_dot]
  simp only [hA, hB, dotProduct, Fin.sum_univ_three]; ring

section Euler

variable {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L)
include hH

theorem euler_H : euler H = (L : Poly) * H := by
  have := hH.sum_X_mul_pderiv
  simp only [euler, Xv, grad, dotProduct, nsmul_eq_mul] at this ⊢
  exact this

theorem euler_gradH (j : Fin 3) : euler (grad H j) = ((L : Poly) - 1) * grad H j :=
  euler_pderiv_of (euler_H hH) (fun i => by simp) j

theorem euler_G : euler (Gp H) = (2 * (L : Poly) - 2) * Gp H := by
  rw [Gp, euler_dot_of (euler_gradH hH) (euler_gradH hH)]; ring

theorem euler_gradG (j : Fin 3) : euler (grad (Gp H) j) = (2 * (L : Poly) - 3) * grad (Gp H) j := by
  rw [grad, euler_pderiv_of (euler_G hH) (fun i => by simp [Derivation.leibniz]) j]; ring

theorem euler_K : euler (Kp H) = (3 * (L : Poly) - 4) * Kp H := by
  rw [Kp, euler_dot_of (euler_gradH hH) (euler_gradG hH)]; ring

theorem euler_gradK (j : Fin 3) : euler (grad (Kp H) j) = (3 * (L : Poly) - 5) * grad (Kp H) j := by
  rw [grad, euler_pderiv_of (euler_K hH) (fun i => by simp [Derivation.leibniz]) j]; ring

theorem euler_M : euler (Mp H) = (4 * (L : Poly) - 6) * Mp H := by
  rw [Mp, euler_dot_of (euler_gradH hH) (euler_gradK hH)]; ring

/-! ## The dot-product relations for the polynomial atoms -/

theorem dot_V_V_poly :
    Vv (L : Poly) H Sp Xv (grad H) ⬝ᵥ Vv (L : Poly) H Sp Xv (grad H) = Sp * Q1p L H :=
  dot_V_V (G := Gp H) Xv_dot_Xv (euler_H hH) rfl

theorem dot_V_a_poly :
    Vv (L : Poly) H Sp Xv (grad H) ⬝ᵥ lc (at5 L H aC) (frame H) = Sp * P1p L H :=
  dot_V_a Xv_dot_Xv (euler_H hH) (euler_G hH) (euler_K hH) (euler_M hH) rfl rfl rfl

theorem dot_V_b_poly :
    2 * (Vv (L : Poly) H Sp Xv (grad H) ⬝ᵥ lc (at5 L H bC) (frame H)) = Sp * W1p L H :=
  dot_V_b Xv_dot_Xv (euler_H hH) (euler_G hH) (euler_K hH) (euler_M hH) rfl rfl rfl

theorem dot_x_a_poly : Xv ⬝ᵥ lc (at5 L H aC) (frame H) = -(2 * ((L : Poly) + 2)) * Sp * Q1p L H :=
  dot_x_a Xv_dot_Xv (euler_H hH) (euler_G hH) (euler_K hH) (euler_M hH)

theorem dot_x_b_poly : Xv ⬝ᵥ lc (at5 L H bC) (frame H) = -(3 * (L : Poly) + 7) * Sp * P1p L H :=
  dot_x_b Xv_dot_Xv (euler_H hH) (euler_G hH) (euler_K hH) (euler_M hH)

theorem dot_x_c_poly :
    Xv ⬝ᵥ lc (at5 L H cC) (frame H) = -(4 * (L : Poly) + 10) * Sp * W1p L H :=
  dot_x_c Xv_dot_Xv (euler_H hH) (euler_G hH) (euler_K hH) (euler_M hH)

end Euler

end PlasmaLean.Fields.NullCone

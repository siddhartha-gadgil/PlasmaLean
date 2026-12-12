/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConePoly
public import PlasmaLean.Theory.Fields.LeadingMultipole
public import PlasmaLean.Theory.Fields.KelvinTransform
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# The leading-multipole identity on the null cone: the analytic bridge
-/

open Set Metric Filter Topology InnerProductSpace MvPolynomial
open scoped RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank Matrix

/-- Evaluate a polynomial vector at a point of space. -/
def evv (x : Space) (P : Fin 3 → Poly) : Space := WithLp.toLp 2 (fun i => eval x (P i))

@[simp] theorem evv_apply (x : Space) (P : Fin 3 → Poly) (i : Fin 3) :
    evv x P i = eval x (P i) := rfl

theorem inner_evv (x : Space) (P Q : Fin 3 → Poly) :
    ⟪evv x P, evv x Q⟫ = eval x (P ⬝ᵥ Q) := by
  simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, mul_comm]

theorem eval_Sp (x : Space) : eval x Sp = ‖x‖ ^ 2 := by
  rw [Sp, eval_normSq, EuclideanSpace.norm_sq_eq]
  simp

theorem evv_smul (x : Space) (c : Poly) (P : Fin 3 → Poly) :
    evv x (c • P) = eval x c • evv x P := by
  ext i; simp

theorem evv_sub (x : Space) (P Q : Fin 3 → Poly) : evv x (P - Q) = evv x P - evv x Q := by
  ext i; simp

theorem evv_Xv (x : Space) : evv x Xv = x := by
  ext i; simp [Xv]

theorem hasGradientAt_eval (F : Poly) (x : Space) :
    HasGradientAt (fun y : Space => eval y F) (evv x (grad F)) x := by
  have h := (F.hasFDerivAt_eval (EuclideanSpace.equiv (Fin 3) ℝ x)).comp x
    (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt
  have hd : DifferentiableAt ℝ (fun y : Space => eval y F) x := h.differentiableAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd.hasFDerivAt using 1
  ext v
  rw [fderiv_eval_euclidean_apply]
  simp [PiLp.inner_apply, grad, Fin.sum_univ_three, mul_comm]

/-- **Gradient of `‖x‖^(−e) F`** off the origin: `‖x‖^(−e−2) (S ∇F − e F x)`. -/
theorem hasGradientAt_normPow_mul (e : ℕ) (F : Poly) {x : Space} (hx : x ≠ 0) :
    HasGradientAt (fun y : Space => ‖y‖ ^ (-(e : ℝ)) * eval y F)
      (‖x‖ ^ (-(e : ℝ) - 2) • evv x (hgrad e F)) x := by
  have h1 := TauCeti.hasFDerivAt_norm_rpow_of_ne (-(e : ℝ)) hx
  have h2 := (hasGradientAt_eval F x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1.mul h2 using 1
  ext v
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpow : ‖x‖ ^ (-(e : ℝ)) = ‖x‖ ^ (-(e : ℝ) - 2) * ‖x‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hx)]; norm_num
  simp only [hgrad, evv_sub, evv_smul, eval_Sp, evv_Xv, toDual_apply_apply, inner_smul_left,
    inner_sub_left, add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, map_mul, map_natCast, RCLike.conj_to_real,
    InnerProductSpace.toDual_apply_apply]
  rw [hpow]
  ring

/-- A function equal to `‖y‖^(−e) F` off the origin has the gradient of that expression. -/
theorem gradient_of_eq {f : Space → ℝ} {e : ℕ} {F : Poly}
    (hf : ∀ y, y ≠ 0 → f y = ‖y‖ ^ (-(e : ℝ)) * eval y F) {x : Space} (hx : x ≠ 0) :
    ∇ f x = ‖x‖ ^ (-(e : ℝ) - 2) • evv x (hgrad e F) := by
  have hev : f =ᶠ[𝓝 x] fun y => ‖y‖ ^ (-(e : ℝ)) * eval y F :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => hf y hy
  exact ((hasGradientAt_normPow_mul e F hx).congr_of_eventuallyEq hev).gradient

theorem rpow_mul_rpow_norm {x : Space} (hx : x ≠ 0) (a b : ℝ) :
    ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) :=
  (Real.rpow_add (norm_pos_iff.mpr hx) a b).symm

theorem norm_sq_eq_rpow (x : Space) : ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ) := by
  rw [← Real.rpow_natCast]; norm_num

theorem hgrad_C_mul (e : ℕ) (c : ℝ) (F : Poly) : hgrad e (C c * F) = (C c : Poly) • hgrad e F := by
  funext i
  simp [hgrad, grad, Derivation.leibniz]
  ring

theorem tripleDet_evv (x : Space) (a b c : Fin 3 → Poly) :
    tripleDet (evv x a) (evv x b) (evv x c) = eval x (a ⬝ᵥ b ⨯₃ c) := by
  simp [tripleDet, cross, cross_apply, PiLp.inner_apply, dotProduct, Fin.sum_univ_three]
  ring

section Field

variable (L : ℕ) (H : Poly)

/-- `V = S ∇H − m H x`. -/
abbrev Vp : Fin 3 → Poly := Vv (L : Poly) H Sp Xv (grad H)

/-- The field `B = ∇(‖x‖^(−m) H) = ‖x‖^(−(m+2)) V`, `m = 2L + 1`. -/
def Bf (y : Space) : Space := ‖y‖ ^ (-((2 * L + 3 : ℕ) : ℝ)) • evv y (Vp L H)

theorem hgrad_H : hgrad (2 * L + 1) H = Vp L H := by
  funext i
  simp [hgrad, grad, Xv]

theorem gradient_pot {x : Space} (hx : x ≠ 0) :
    ∇ (fun y : Space => ‖y‖ ^ (-((2 * L + 1 : ℕ) : ℝ)) * eval y H) x = Bf L H x := by
  rw [gradient_of_eq (fun y _ => rfl) hx, hgrad_H, Bf]
  congr 2
  push_cast; ring

/-- **One step of `q ↦ p ↦ w`.** -/
theorem along_Bf {f : Space → ℝ} {e e' : ℕ} {F F' : Poly}
    (hf : ∀ y, y ≠ 0 → f y = ‖y‖ ^ (-(e : ℝ)) * eval y F)
    (hF' : Vp L H ⬝ᵥ hgrad e F = Sp * F') (he' : 2 * L + 3 + e = e') {y : Space} (hy : y ≠ 0) :
    along (Bf L H) f y = ‖y‖ ^ (-(e' : ℝ)) * eval y F' := by
  rw [along_eq_inner, gradient_of_eq hf hy, Bf, inner_smul_left, inner_smul_right, inner_evv,
    hF', map_mul, eval_Sp, norm_sq_eq_rpow, RCLike.conj_to_real]
  rw [← he']
  simp only [← mul_assoc, rpow_mul_rpow_norm hy]
  congr 2
  push_cast; ring

end Field

theorem half_mul_two : (C (1 / 2 : ℝ) : Poly) * 2 = 1 := by
  rw [← map_ofNat C 2, ← C_mul]; norm_num

section Rank

variable {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L)
include hH

theorem qB_Bf {y : Space} (hy : y ≠ 0) :
    qB (Bf L H) y = ‖y‖ ^ (-((4 * L + 4 : ℕ) : ℝ)) * eval y (Q1p L H) := by
  rw [qB, ← real_inner_self_eq_norm_sq, Bf, inner_smul_left, inner_smul_right, inner_evv,
    dot_V_V_poly hH, map_mul, eval_Sp, norm_sq_eq_rpow, RCLike.conj_to_real]
  simp only [← mul_assoc, rpow_mul_rpow_norm hy]
  congr 2
  push_cast; ring

theorem pB_Bf {y : Space} (hy : y ≠ 0) :
    pB (Bf L H) y = ‖y‖ ^ (-((6 * L + 7 : ℕ) : ℝ)) * eval y (P1p L H) :=
  along_Bf L H (fun z hz => qB_Bf hH hz) (by rw [hgrad_Q1p]; exact dot_V_a_poly hH)
    (by ring) hy

theorem wB_Bf {y : Space} (hy : y ≠ 0) :
    wB (Bf L H) y = ‖y‖ ^ (-((8 * L + 10 : ℕ) : ℝ)) * eval y (C (1 / 2 : ℝ) * W1p L H) := by
  refine along_Bf L H (fun z hz => pB_Bf hH hz) ?_ (by ring) hy
  rw [hgrad_P1p]
  have h := dot_V_b_poly hH
  set d := Vp L H ⬝ᵥ lc (at5 L H bC) (frame H)
  linear_combination (C (1 / 2 : ℝ) : Poly) * h - d * half_mul_two

/-- The vectors `a, b, c` for the polynomial atoms. -/
abbrev aP (L : ℕ) (H : Poly) : Fin 3 → Poly := lc (at5 L H aC) (frame H)
/-- `b`. -/
abbrev bP (L : ℕ) (H : Poly) : Fin 3 → Poly := lc (at5 L H bC) (frame H)
/-- `c`. -/
abbrev cP (L : ℕ) (H : Poly) : Fin 3 → Poly := lc (at5 L H cC) (frame H)

/-- **The rank form of `B` is a positive multiple of `det(a, b, c)`.** -/
theorem rankForm_Bf {x : Space} (hx : x ≠ 0) :
    rankForm (Bf L H) x =
      (‖x‖ ^ (-((4 * L + 4 : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((6 * L + 7 : ℕ) : ℝ) - 2) *
        (‖x‖ ^ (-((8 * L + 10 : ℕ) : ℝ) - 2) * (1 / 2))) *
        eval x (aP L H ⬝ᵥ bP L H ⨯₃ cP L H) := by
  rw [rankForm, gradient_of_eq (fun z hz => qB_Bf hH hz) hx,
    gradient_of_eq (fun z hz => pB_Bf hH hz) hx, gradient_of_eq (fun z hz => wB_Bf hH hz) hx,
    hgrad_C_mul, hgrad_Q1p, hgrad_P1p, hgrad_W1p, evv_smul, eval_C, smul_smul,
    tripleDet_smul_smul_smul, tripleDet_evv]

/-- `Θ = L H ∇G − 2(L−1) G ∇H`. -/
def Theta (L : ℕ) (H : Poly) : Fin 3 → Poly :=
  ((L : Poly) * H) • grad (Gp H) - (2 * ((L : Poly) - 1) * Gp H) • grad H

/-- The polynomial vector `Z = c₀ H¹¹ (x × Θ) + S R` of (13). -/
def Zp (L : ℕ) (H : Poly) : Fin 3 → Poly :=
  (c0 (L : Poly) * H ^ 11) • (Xv ⨯₃ Theta L H) +
    Sp • remainder (L : Poly) H (Gp H) (Kp H) (Mp H) Sp (frame H)

/-- **The polynomial identity** `S³ Z + P1 Q1 det(a, b, c) x = 0`. -/
theorem poly_identity :
    Sp • (Sp ^ 2 • Zp L H) + (P1p L H * Q1p L H * (aP L H ⬝ᵥ bP L H ⨯₃ cP L H)) • Xv = 0 := by
  have h1 := smul_cross_add (L : Poly) Sp (Q1p L H) (P1p L H) (W1p L H) Xv (aP L H) (bP L H)
    (cP L H) (dot_x_a_poly hH) (dot_x_b_poly hH) (dot_x_c_poly hH)
  have hu := lc_uC (L : Poly) H (Gp H) (Kp H) (Mp H) Sp (frame H)
  have hw := lc_wC (L : Poly) H (Gp H) (Kp H) (Mp H) Sp (frame H)
  rw [← hu, ← hw, cross_u_w] at h1
  convert h1 using 3
  simp [Zp, Theta, frame]

/-- **The analytic bridge.** If `R(B) = 0` at `x ≠ 0` for `B = ∇(‖x‖^(−m) H)`, the polynomial
vector `Z` of (13) vanishes at `x`. -/
theorem eval_Zp_eq_zero {x : Space} (hx : x ≠ 0) (hR : rankForm (Bf L H) x = 0) (i : Fin 3) :
    eval x (Zp L H i) = 0 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rankForm_Bf hH hx] at hR
  have hdet : eval x (aP L H ⬝ᵥ bP L H ⨯₃ cP L H) = 0 := by
    refine (mul_eq_zero.mp hR).resolve_left ?_
    have := Real.rpow_pos_of_pos hpos
    positivity
  have h := congrArg (eval x) (congrFun (poly_identity hH) i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow, eval_Sp,
    hdet, mul_zero, zero_mul, add_zero] at h
  have hn : ‖x‖ ≠ 0 := hpos.ne'
  simpa [hn] using h

end Rank

end PlasmaLean.Fields.NullCone

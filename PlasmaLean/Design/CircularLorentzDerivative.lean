/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PlasmaLean.Kernel.Equilibrium
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
/-! # Corrected distance along a Lorentz orbit

The pointwise cancellation in the first-contact argument of
`paper/lorentz-retention.tex`. Write a for charge divided by mass.
The norm of Vec3 is the maximum component norm, bounded by Euclidean speed.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz
open Matrix

def coeff (a : ℝ) (B n : Vec3 → Vec3) (y : Vec3) : Vec3 :=
  (a * (B y ⬝ᵥ B y))⁻¹ • (B y ⨯₃ n y)

def corrected (a L : ℝ) (B n : Vec3 → Vec3) (r : Vec3 → ℝ) (x v : ℝ → Vec3)
    (t : ℝ) : ℝ :=
  r (x t) + L⁻¹ * (v t ⬝ᵥ coeff a B n (x t))

variable {a L t : ℝ} {B n : Vec3 → Vec3} {r : Vec3 → ℝ} {x v : ℝ → Vec3}
    {R : Vec3 →L[ℝ] ℝ} {K : Vec3 →L[ℝ] Vec3}

theorem corrected_eq :
    corrected a L B n r x v t = r (x t) +
    (a*L)⁻¹ * (n (x t) ⬝ᵥ (v t ⨯₃ B (x t))) / (B (x t) ⬝ᵥ B (x t)) := by
  unfold corrected coeff
  rw [dotProduct_smul, smul_eq_mul, ← triple_product_permutation (n (x t))]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

theorem dot_deriv {u : ℝ → Vec3} {p q : Vec3}
    (hv : HasDerivAt v p t) (hu : HasDerivAt u q t) :
    HasDerivAt (fun τ => v τ ⬝ᵥ u τ) (p ⬝ᵥ u t + v t ⬝ᵥ q) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i τ => v τ i * u τ i)
    (fun i _ => (hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hu i))

theorem speed_derivative
    (hv : HasDerivAt v ((a*L) • (v t ⨯₃ B (x t))) t) :
    HasDerivAt (fun τ => v τ ⬝ᵥ v τ) 0 t := by
  apply (dot_deriv hv hv).congr_deriv
  rw [dotProduct_comm _ (v t), dotProduct_smul, dot_self_cross, smul_zero, add_zero]

/-- A bound on initial Euclidean speed controls all three components for the
whole time interval, with no lower bound on the field required. -/
theorem speed_bound {H s : ℝ}
    (hv : ∀ τ ∈ Set.Icc 0 H, HasDerivAt v ((a*L) • (v τ ⨯₃ B (x τ))) τ)
    (ini : v 0 ⬝ᵥ v 0 ≤ s^2) (ps : 0 ≤ s) :
    ∀ τ ∈ Set.Icc 0 H, ‖v τ‖ ≤ s := by
  have mono : AntitoneOn (fun τ => v τ ⬝ᵥ v τ) (Set.Icc 0 H) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun τ h => (speed_derivative (hv τ h)).continuousAt.continuousWithinAt
    · exact fun τ h =>
        (speed_derivative (hv τ (interior_subset h))).differentiableAt.differentiableWithinAt
    · exact fun τ h => (speed_derivative (hv τ (interior_subset h))).deriv.le
  intro τ h
  have p := (mono (Set.left_mem_Icc.mpr (h.1.trans h.2)) h h.1).trans ini
  rw [pi_norm_le_iff_of_nonneg ps]
  intro i
  rw [Real.norm_eq_abs, ← abs_of_nonneg ps, ← sq_le_sq, sq]
  exact le_trans (Finset.single_le_sum (f := fun j => v τ j * v τ j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) p

theorem corrected_derivative (ha : a ≠ 0) (hl : L ≠ 0)
    (hb : B (x t) ⬝ᵥ B (x t) ≠ 0)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v ((a*L) • (v t ⨯₃ B (x t))) t)
    (hr : HasFDerivAt r R (x t)) (hn : ∀ w, R w = w ⬝ᵥ n (x t))
    (hk : HasFDerivAt (coeff a B n) K (x t)) :
    HasDerivAt (corrected a L B n r x v)
      ((v t ⬝ᵥ B (x t)) * (B (x t) ⬝ᵥ n (x t)) / (B (x t) ⬝ᵥ B (x t)) +
        L⁻¹ * (v t ⬝ᵥ K (v t))) t := by
  have h := dot_deriv hv (hk.comp_hasDerivAt t hx)
  apply ((hr.comp_hasDerivAt t hx).add (h.const_mul L⁻¹)).congr_deriv
  simp only [hn, Function.comp_apply, coeff, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross_dot_cross]
  field_simp
  ring

theorem dot_le (u w : Vec3) : |u ⬝ᵥ w| ≤ 3 * ‖u‖ * ‖w‖ := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |u i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖u‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- Along a Lorentz path in the collar, the correction is small and
its derivative cancels all but a quadratic speed error divided by L.
The hypotheses on A, C₀ and D are spatial coefficient bounds only. -/
theorem collar_estimates {A C₀ D s : ℝ} (ha : a ≠ 0) (hl : 0 < L)
    (hb : B (x t) ⬝ᵥ B (x t) ≠ 0)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v ((a*L) • (v t ⨯₃ B (x t))) t)
    (hr : HasFDerivAt r R (x t)) (hn : ∀ w, R w = w ⬝ᵥ n (x t))
    (hk : HasFDerivAt (coeff a B n) K (x t))
    (speed : ‖v t‖ ≤ s) (near : r (x t) ≤ 5*(C₀*s/L))
    (h₀ : 3*‖coeff a B n (x t)‖ ≤ C₀) (pa : 0 ≤ A)
    (hA : 3*‖B (x t)‖*|(B (x t) ⬝ᵥ n (x t))/(B (x t) ⬝ᵥ B (x t))| ≤ A*r (x t))
    (hD : 3*‖K‖ ≤ D) :
    |corrected a L B n r x v t - r (x t)| ≤ C₀*s/L ∧
    DifferentiableAt ℝ (corrected a L B n r x v) t ∧
    |deriv (corrected a L B n r x v) t| ≤ (5*A*C₀+D)*s^2/L := by
  have ps := (norm_nonneg _).trans speed
  constructor
  · unfold corrected
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hl)]
    have h := mul_le_mul h₀ speed (norm_nonneg _) (by linarith [norm_nonneg (coeff a B n (x t))])
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [dot_le (v t) (coeff a B n (x t))])
      (inv_pos.mpr hl).le
  refine ⟨(corrected_derivative ha hl.ne' hb hx hv hr hn hk).differentiableAt,?_⟩
  rw [(corrected_derivative ha hl.ne' hb hx hv hr hn hk).deriv, mul_div_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hl)]
  have f : |v t ⬝ᵥ B (x t)| ≤ s * (3 * ‖B (x t)‖) := by
    linarith [dot_le (v t) (B (x t)), mul_le_mul_of_nonneg_right speed (norm_nonneg (B (x t)))]
  have d : |v t ⬝ᵥ K (v t)| ≤ D*s^2 := by
    have kc := K.le_opNorm (v t)
    have kd := kc.trans (mul_le_mul_of_nonneg_left speed (norm_nonneg K))
    calc
      _ ≤ 3 * ‖v t‖ * ‖K (v t)‖ := dot_le _ _
      _ ≤ 3 * s * (‖K‖ * s) :=
        mul_le_mul (by linarith) kd (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hD (sq_nonneg s)]
  refine (add_le_add (mul_le_mul_of_nonneg_right f (abs_nonneg _))
    (mul_le_mul_of_nonneg_left d (inv_pos.mpr hl).le)).trans ?_
  rw [mul_assoc s]
  have fm := hA.trans (mul_le_mul_of_nonneg_left near pa)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left fm ps) _).trans ?_
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Lorentz

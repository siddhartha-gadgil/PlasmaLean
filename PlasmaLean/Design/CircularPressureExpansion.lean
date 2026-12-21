/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureTrace

/-! # Fifth-order error of the quartic pressure trace -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Fields
open scoped RealInnerProductSpace

theorem pressure_expansion {B X Y Z W : Space} {M t : ℝ}
    (hx : ⟪X,B⟫ = 1) (hy : ⟪Y,B⟫ = -‖X‖^2 / 2) (hz : ⟪Z,B⟫ = -⟪X,Y⟫)
    (hw : ⟪W,B⟫ = -⟪X,Z⟫ - ‖Y‖^2 / 2)
    (bx : ‖X‖^2 ≤ M) (by' : ‖Y‖^2 ≤ M) (bz : ‖Z‖^2 ≤ M) (bw : ‖W‖^2 ≤ M)
    (ht : |t| ≤ 1) :
    |‖B+t•X+t^2•Y+t^3•Z+t^4•W‖^2-‖B‖^2-2*t| ≤ 10*M*|t|^5 := by
  have err : ‖B+t•X+t^2•Y+t^3•Z+t^4•W‖^2-‖B‖^2-2*t =
      2*(t^5*⟪X,W⟫) + 2*(t^5*⟪Y,Z⟫) + 2*(t^6*⟪Y,W⟫) +
      t^6*⟪Z,Z⟫ + 2*(t^7*⟪Z,W⟫) + t^8*⟪W,W⟫ := by
    simp only [norm_add_sq_real,inner_add_left,real_inner_smul_right,real_inner_smul_left,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_self_eq_norm_sq]
    rw [← real_inner_comm B X,← real_inner_comm B Y,← real_inner_comm B Z,← real_inner_comm B W,
      hx,hy,hz,hw]
    ring
  have bound {U V : Space} (hu : ‖U‖^2 ≤ M) (hv : ‖V‖^2 ≤ M)
      (n : ℕ) (hn : 5 ≤ n) : |t^n*⟪U,V⟫| ≤ M*|t|^5 := by
    have b : |⟪U,V⟫| ≤ M := (abs_real_inner_le_norm U V).trans
      (by nlinarith [sq_nonneg (‖U‖-‖V‖)])
    rw [abs_mul,abs_pow,mul_comm]
    exact mul_le_mul b (pow_le_pow_of_le_one (abs_nonneg _) ht hn)
      (by positivity) ((abs_nonneg _).trans b)
  obtain ⟨a,a'⟩ := abs_le.mp (bound bx bw 5 le_rfl)
  obtain ⟨b,b'⟩ := abs_le.mp (bound by' bz 5 le_rfl)
  obtain ⟨c,c'⟩ := abs_le.mp (bound by' bw 6 (by norm_num))
  obtain ⟨d,d'⟩ := abs_le.mp (bound bz bz 6 (by norm_num))
  obtain ⟨e,e'⟩ := abs_le.mp (bound bz bw 7 (by norm_num))
  obtain ⟨f,f'⟩ := abs_le.mp (bound bw bw 8 (by norm_num))
  rw [err,abs_le]
  constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow

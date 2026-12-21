/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConeComparison
public import PlasmaLean.Design.CircularCriticalViscosity

/-! # Control of the incoming direction at a differentiability point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}


variable {W : Space} {c C D r ε : ℝ}

def direction (x : Space) := ‖x‖⁻¹ • x

def Incoming (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (F : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) (c D r : ℝ) (y : ℝ × ℝ) : Prop :=
  ‖q-y‖ ≤ r ∧ c*r ≤ ‖A q (q-y)‖ ∧ ‖A q (q-y)‖ - D*r^2 ≤ F q - F y

theorem direction_gap {v : Space} (hv : 0 < ‖v‖) (hw : ‖W‖ = 1) (ep : 0 ≤ ε)
    (gap : 2*(‖v‖-⟪W,v⟫) ≤ ε^2*‖v‖) : ‖W - direction v‖ ≤ ε := by
  have n : ‖direction v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hv)
  have e : ‖W-direction v‖^2 * ‖v‖ = 2*(‖v‖-⟪W,v⟫) := by
    rw [norm_sub_sq_real,hw,n,direction,real_inner_smul_right]
    field_simp
    ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (e.trans_le gap) hv) ep

theorem incoming_near (df : DifferentiableAt ℝ F q)
    (hw : ‖W‖ = 1) (dual : ∀ v, fderiv ℝ F q v = ⟪W,A q v⟫)
    (cp : 0 < c) (dp : 0 < D) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ r, 0 < r → r ≤ η → ∀ y, Incoming A F q c D r y →
      ‖W - direction (A q (q-y))‖ ≤ ε := by
  let d := ε^2*c/4
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨a,pa,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (df.hasFDerivAt.isLittleO.bound pd)
  refine ⟨min a (d/D),by positivity,?_⟩
  rintro s sp le y ⟨b,lo,hi⟩
  have yb : ‖y-q‖ ≤ s := by rwa [norm_sub_rev]
  have est : ‖F y - F q - fderiv ℝ F q (y-q)‖ ≤ d*‖y-q‖ :=
    sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact yb.trans (le_min_iff.mp le).1))
  rw [Real.norm_eq_abs,abs_le,← neg_sub q y,map_neg,dual] at est
  have g : D*s^2 ≤ d*s := by
    have l := (le_div_iff₀ dp).mp (le_min_iff.mp le).2
    nlinarith [mul_le_mul_of_nonneg_right l sp.le]
  apply direction_gap ((mul_pos cp sp).trans_le lo) hw ep.le
  have l := mul_le_mul_of_nonneg_left lo (sq_nonneg ε)
  have upper := mul_le_mul_of_nonneg_left b pd.le
  rw [norm_neg] at est
  unfold d at *
  linarith [est.1]

end PlasmaLean.Circular.Construction.Flow

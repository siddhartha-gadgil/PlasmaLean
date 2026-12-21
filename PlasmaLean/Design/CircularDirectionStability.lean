/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIncomingDirection

/-! # Comparing viscosity gradients with smooth reference directions -/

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


/-- The scale and tolerances do not depend on the point of differentiation. -/
theorem direction_stability {E : ℝ} (cp : 0 < c) (Cp : 0 < C) (ep : 0 < E) (pe : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
      {q : ℝ × ℝ} {W V : Space}, ViscosityEikonal A F → Dominated A F →
      (∀ z v, c*‖v‖ ≤ ‖A z v‖) → (∀ z v, ‖A z v‖ ≤ C*‖v‖) →
      (∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖) →
      (∀ x y, ‖x-y‖ ≤ 1 → F x - F y ≤ G x - G y + r^2) →
      (∀ x y, G x-G y ≤ fderiv ℝ G x (x-y) + E*‖x-y‖^2) →
      (∀ v, fderiv ℝ G q v ≤ ⟪V,A q v⟫ + r*‖v‖) → ‖V‖ = 1 →
      DifferentiableAt ℝ F q → ‖W‖ = 1 → (∀ v, fderiv ℝ F q v = ⟪W,A q v⟫) →
      ‖W-V‖ < ε := by
  let D := C + 2*C^2/c
  let L := 1+3*(4*(6*D)/(c/2))
  have dp : 0 < D := by unfold D; positivity
  have lp : 0 < L := by unfold L; positivity
  have z : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, L*√r < ε/2 :=
    (z.sqrt.const_mul L).eventually (gt_mem_nhds (by simpa using half_pos pe))
  obtain ⟨r,hr,sm⟩ := (near.and (Ioo_mem_nhdsGT (show 0 < min 1
    (min (c/(12*D)) ((ε/2)^2*(c/2)/(2*(D+E+2)))) by positivity))).exists
  obtain ⟨rp,lt⟩ := sm
  obtain ⟨one,lt⟩ := lt_min_iff.mp lt
  obtain ⟨l₁,l₂⟩ := lt_min_iff.mp lt
  have small : 12*D*r ≤ c := by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp l₁).le
  refine ⟨r,rp,?_⟩
  intro A F G q W V sol dom lo hi lip inc taylor lin vn df wn dual
  obtain ⟨y,⟨dist,lb,up⟩,ang⟩ := incoming_direction sol dom cp Cp lo hi lip rfl rp small df wn dual
  have gap : ‖A q (q-y)‖-⟪V,A q (q-y)⟫ ≤ (D+E+2)*r^2 := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) ep.le
    have b := mul_le_mul_of_nonneg_left dist rp.le
    change ‖A q (q-y)‖ - D*r^2 ≤ _ at up
    linarith [inc q y (dist.trans one.le),taylor q y,lin (q-y)]
  have close : ‖V - direction (A q (q-y))‖ ≤ ε/2 := by
    apply direction_gap ((mul_pos (half_pos cp) rp).trans_le lb) vn (half_pos pe).le
    have l := (lt_div_iff₀ (by positivity : 0 < 2*(D+E+2))).mp l₂
    linarith [mul_le_mul_of_nonneg_left lb (sq_nonneg (ε/2)),mul_lt_mul_of_pos_right l rp]
  change _ ≤ L*√r at ang
  rw [norm_sub_rev] at close
  linarith [norm_sub_le_norm_sub_add_norm_sub W (direction (A q (q-y))) V]

end PlasmaLean.Circular.Construction.Flow

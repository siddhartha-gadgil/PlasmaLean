/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIncoming
public import PlasmaLean.Design.CircularConeStep

/-! # Extending near-maximal descent to a fixed scale -/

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

private theorem double_incoming (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (d : D = C + 2*C^2/c) (rp : 0 < r) (small : 12*D*r ≤ c)
    {y : ℝ × ℝ} (inc : Incoming A F q (c/2) D r y) :
    ∃ z, Incoming A F q (c/2) D (2*r) z ∧
      ‖direction (A q (q-y)) - direction (A q (q-z))‖ ≤ (4*(6*D)/(c/2))*√r := by
  have cd : C ≤ D := by rw [d]; exact le_add_of_nonneg_right (by positivity)
  have dp := Cp.trans_le cd
  obtain ⟨near,lb,up⟩ := inc
  obtain ⟨z,dist,e⟩ := cone_step sol cp Cp lo hi lip rp
    (by nlinarith [mul_le_mul_of_nonneg_right cd rp.le]) near
  rw [← d] at e
  have tri : ‖q-z‖ ≤ 2*r := by linarith [norm_sub_le_norm_sub_add_norm_sub q y z]
  have sum : q-y+(y-z) = q-z := by abel
  have a : ‖A q (q-z)‖ ≤ ‖A q (q-y)‖ + ‖A q (y-z)‖ := by
    rw [← sum,map_add]; exact norm_add_le _ _
  have gap : ‖A q (q-y)‖ + ‖A q (y-z)‖ - ‖A q (q-y+(y-z))‖ ≤ 6*D*r^2 := by
    rw [sum]
    have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) tri 2) Cp.le
    linarith [cone_upper dom lip q z,mul_le_mul_of_nonneg_right cd (sq_nonneg r)]
  have zlo := lo q (y-z)
  rw [dist] at zlo
  have bd (v) (hv : ‖v‖ ≤ r) : ‖A q v‖ ≤ 6*D*r :=
    (hi q v).trans (mul_le_mul (by linarith) hv (norm_nonneg _) (by positivity))
  have angle := cone_sum_comparison rp (half_pos cp) (by positivity : 0 < 6*D)
    lb (by linarith [mul_pos cp rp] : c/2*r ≤ ‖A q (y-z)‖) (bd _ near) (bd _ dist.le) gap
  rw [sum] at angle gap
  refine ⟨z,⟨tri,?_,?_⟩,angle⟩
  · linarith [mul_le_mul_of_nonneg_right small rp.le]
  · linarith [mul_pos dp (sq_pos_of_pos rp)]

theorem incoming_direction (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (d : D = C + 2*C^2/c) (rp : 0 < r) (small : 12*D*r ≤ c)
    (df : DifferentiableAt ℝ F q) (hw : ‖W‖ = 1)
    (dual : ∀ v, fderiv ℝ F q v = ⟪W,A q v⟫) :
    ∃ y, Incoming A F q (c/2) D r y ∧
      ‖W - direction (A q (q-y))‖ ≤ (1+3*(4*(6*D)/(c/2)))*√r := by
  have cd : C ≤ D := by rw [d]; exact le_add_of_nonneg_right (by positivity)
  have dp := Cp.trans_le cd
  let L := 4*(6*D)/(c/2)
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨η,ep,start⟩ := incoming_near df hw dual (half_pos cp) dp (sqrt_pos_of_pos rp)
  have aux (n : ℕ) (s : ℝ) (sp : 0 < s) (sr : s ≤ r) (se : s ≤ 2^n*η) :
      ∃ y, Incoming A F q (c/2) D s y ∧ ‖W - direction (A q (q-y))‖ ≤ √r+3*L*√s := by
    have xs : 12*D*s ≤ c := (mul_le_mul_of_nonneg_left sr (by positivity)).trans small
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul] at se
      have clos : ‖q-q‖ ≤ s := by simpa using sp.le
      obtain ⟨y,dist,e⟩ := cone_step sol cp Cp lo hi lip sp
        (by nlinarith [mul_le_mul_of_nonneg_right cd sp.le]) clos
      have h : Incoming A F q (c/2) D s y := by
        refine ⟨dist.le,?_,by rwa [d]⟩
        have b := lo q (q-y)
        rw [dist] at b
        linarith [mul_pos cp sp]
      exact ⟨y,h,(start s sp se y h).trans (le_add_of_nonneg_right (by positivity))⟩
    | succ n ih =>
      rw [pow_succ] at se
      obtain ⟨y,inc,le⟩ := ih (s/2) (by positivity) (by linarith) (by linarith) (by linarith)
      obtain ⟨z,iz,b⟩ := double_incoming sol dom cp Cp lo hi lip d (half_pos sp) (by linarith) inc
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at iz
      refine ⟨z,iz,?_⟩
      have step : 4*√(s/2) ≤ 3*√s := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt sp.le]
        linarith
      change _ ≤ L*√(s/2) at b
      linarith [norm_sub_le_norm_sub_add_norm_sub W (direction (A q (q-y))) (direction (A q (q-z))),
        mul_le_mul_of_nonneg_left step lp.le]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/η) (by norm_num : (1:ℝ) < 2)
  obtain ⟨y,i,b⟩ := aux n r rp le_rfl ((div_lt_iff₀ ep).mp hn).le
  exact ⟨y,i,by rw [add_mul,one_mul]; exact b⟩

end PlasmaLean.Circular.Construction.Flow

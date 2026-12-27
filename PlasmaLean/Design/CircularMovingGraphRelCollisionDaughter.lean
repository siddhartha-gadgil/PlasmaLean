/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionSmooth
public import PlasmaLean.Design.CircularMovingGraphRelCollisionWindow

/-! # Uniform injectivity of the daughter momentum maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- The scalar longitudinal correction with total momentum P variable and the
center momentum w and invariant mass W held fixed. -/
def longitudinal (W : ℝ) (w P : Space) : ℝ := ⟪P,w⟫/(H W P+W)

/-- Nonlinear part of the boosted momentum map at fixed center data. -/
def correction (W : ℝ) (w P : Space) : Space := (longitudinal W w P/W) • P

/-- Lab momentum map of either product at fixed center energy e and momentum w. -/
def daughter (W e : ℝ) (w P : Space) : Space :=
  w + ((e/W) • P + correction W w P)

/-- This is precisely the spatial component of the boost used for the event. -/
theorem Frame.daughter_eq (f : Frame) (e : ℝ) (w : Space) :
    daughter f.W e w f.P = f.momentum e w := by
  have u : H f.W f.P = f.U := by rw [H,← f.shell,Real.sqrt_sq f.lab_pos.le]
  rw [daughter,correction,longitudinal,u,← add_smul,← add_div]
  rfl

variable {W e : ℝ} {w P R : Space}

/-- Uniform longitudinal shift on the closed lab momentum ball. -/
theorem longitudinal_bound (m : M ≤ W) (k : ‖w‖ ≤ 164000) (p : ‖P‖ ≤ 62000) :
    |longitudinal W w P| ≤ 2200 := by
  have q := M_pos.trans_le m
  have r := H_pos q P
  rw [longitudinal,abs_div,abs_of_pos (add_pos r q),div_le_iff₀ (add_pos r q)]
  refine (abs_real_inner_le_norm P w).trans ?_
  linarith only [mul_le_mul p k (norm_nonneg _) (by norm_num),r,m,masses.2.2.1.1]

/-- Direct Lipschitz estimate obtained by subtracting the two scalar boost equations. -/
theorem longitudinal_lipschitz (m : M ≤ W) (k : ‖w‖ ≤ 164000) (r : ‖R‖ ≤ 62000) :
    |longitudinal W w P-longitudinal W w R| ≤ 0.04*‖P-R‖ := by
  have q := M_pos.trans_le m
  have hp := H_pos q P
  have hr := H_pos q R
  have a := div_mul_cancel₀ ⟪P,w⟫ (add_pos hp q).ne'
  have b := div_mul_cancel₀ ⟪R,w⟫ (add_pos hr q).ne'
  have z : (longitudinal W w P-longitudinal W w R)*(H W P+W) =
      ⟪P-R,w⟫-longitudinal W w R*(H W P-H W R) := by
    rw [inner_sub_left]
    unfold longitudinal
    linarith only [a,b]
  apply le_of_mul_le_mul_right _ (add_pos hp q)
  rw [← abs_of_pos (add_pos hp q),← abs_mul,z]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (add_pos hp q)]
  have j := (abs_real_inner_le_norm (P-R) w).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _))
  have d := mul_le_mul (longitudinal_bound m k r) (H_lipschitz q P R)
    (abs_nonneg _) (by norm_num)
  have s : 166200 ≤ 0.04*(H W P+W) := by linarith only [m,hp,masses.2.2.1.1]
  linarith only [d,j,mul_le_mul_of_nonneg_left s (norm_nonneg (P-R))]

/-- The nonlinear part is uniformly smaller than the invertible linear part.
The estimate is global on the closed ball and does not require any choice of chart. -/
theorem correction_lipschitz (m : M ≤ W) (k : ‖w‖ ≤ 164000)
    (p : ‖P‖ ≤ 62000) (r : ‖R‖ ≤ 62000) :
    ‖correction W w P-correction W w R‖ ≤ 0.0015*‖P-R‖ := by
  have q := M_pos.trans_le m
  have z : correction W w P-correction W w R =
      ((longitudinal W w P-longitudinal W w R)/W) • P + (longitudinal W w R/W) • (P-R) := by
    rw [correction,correction,sub_div,sub_smul,smul_sub]
    abel
  rw [z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos q,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ q]
  have a := mul_le_mul (longitudinal_lipschitz (P := P) m k r) p
    (norm_nonneg _) (by positivity)
  have b := mul_le_mul_of_nonneg_right (longitudinal_bound m k r) (norm_nonneg (P-R))
  have j : 4680 ≤ 0.0015*W := by linarith only [m,masses.2.2.1.1]
  linarith only [a,b,mul_le_mul_of_nonneg_left j (norm_nonneg (P-R))]

/-- Uniform lower separation of daughter momenta. -/
theorem daughter_bound (m : M ≤ W) (k : ‖w‖ ≤ 164000) (s : 0.2 ≤ e/W)
    (p : ‖P‖ ≤ 62000) (r : ‖R‖ ≤ 62000) :
    0.1985*‖P-R‖ ≤ ‖daughter W e w P-daughter W e w R‖ := by
  have z : (e/W) • (P-R) = (daughter W e w P-daughter W e w R) -
      (correction W w P-correction W w R) := by
    rw [daughter,daughter,smul_sub]
    abel
  have l := norm_sub_le (daughter W e w P-daughter W e w R)
    (correction W w P-correction W w R)
  rw [← z,norm_smul,Real.norm_of_nonneg (by linarith only [s] : 0 ≤ e/W)] at l
  linarith only [l,correction_lipschitz m k p r,mul_le_mul_of_nonneg_right s (norm_nonneg (P-R))]

/-- The daughter map has at most one preimage on the whole closed ball. -/
theorem daughter_inj (m : M ≤ W) (k : ‖w‖ ≤ 164000) (s : 0.2 ≤ e/W) :
    InjOn (daughter W e w) {P | ‖P‖ ≤ 62000} := by
  intro P p R r c
  have l := daughter_bound m k s p r
  rw [c,sub_self,norm_zero] at l
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [l,norm_nonneg (P-R)]))

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjoint
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationBound

/-! # A fixed cutoff for every regularization scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

/-- A radial corrector for a positive inverse-cube coefficient. The cap B
bounds momentum and both electric traces, including the charge factor. -/
structure Corrector (α B : ℝ) where
  cut : ContDiffBump (0:ℝ)
  pos : 0 < α
  big : 1 ≤ B
  small : α⁻¹ * B * cut.rOut^2 ≤ 1/4
  C : ℝ
  dominates : B ≤ C
  scale : 2 / cut.rIn ≤ C
  value : α⁻¹ ≤ C
  slope : ∀ r, 0 < r → r ≤ B →
    |deriv (fun s => (-1/α)*cut s*s^3) r| ≤ C * r^2

namespace Corrector
variable {α B ε : ℝ} {p E : Space}

theorem exists_cut (a : 0 < α) (b : 1 ≤ B) : Nonempty (Corrector α B) := by
  have pb := zero_lt_one.trans_le b
  let R := √(α/(4*B))
  have pr : 0 < R := by unfold R; positivity
  let χ : ContDiffBump (0:ℝ) := ⟨R/2,R,half_pos pr,half_lt_self pr⟩
  have h : α⁻¹ * B * R^2 ≤ 1/4 := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have d := χ.contDiff (n:=⊤)
  obtain ⟨D,m⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
    (d.continuous_deriv (by simp)).continuousOn
  let C := max (max B (2/χ.rIn)) (max α⁻¹ (α⁻¹ * (D*B+3)))
  refine ⟨χ,a,b,h,C,le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _),le_max_of_le_right (le_max_left _ _),?_⟩
  intro r l u
  have j : |deriv χ r| ≤ D := by simpa using m r ⟨l.le,u⟩
  have z := (cube l u (d.differentiable (by simp) r)
    (by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) j (-1/α)).2.2
  rw [abs_div,abs_neg,abs_one,abs_of_pos a,one_div] at z
  exact z.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
    (sq_nonneg _))

variable (a : Corrector α B)

/-- Negative reciprocal collision frequency, localized near zero. -/
def H (r : ℝ) := (-1/α)*a.cut r*r^3

theorem regular : ContDiff ℝ ∞ a.H :=
  (contDiff_const.mul a.cut.contDiff).mul (contDiff_id.pow 3)

theorem positive : 0 < a.C := zero_lt_one.trans_le (a.big.trans a.dominates)

theorem cancel {r : ℝ} (l : 0 < r) :
    |1 + α/r^3 * a.H r| ≤ a.C*r := by
  have pa := a.pos
  by_cases hr : r ≤ a.cut.rIn
  · have j := a.cut.one_of_mem_closedBall
      (show r ∈ closedBall (0:ℝ) a.cut.rIn by simpa [abs_of_pos l] using hr)
    rw [H,core_cancel pa l j,abs_zero]
    exact mul_nonneg a.positive.le l.le
  have h : 1 + α/r^3 * a.H r = 1-a.cut r := by
    unfold H
    field_simp
    ring
  rw [h,abs_of_nonneg (sub_nonneg.mpr a.cut.le_one)]
  have m := (div_le_iff₀ a.cut.rIn_pos).mp a.scale
  linarith [a.cut.nonneg' r,mul_le_mul_of_nonneg_left (not_le.mp hr).le a.positive.le]

theorem coeff {r : ℝ} (ε : ℝ) (l : 0 < r) (u : r ≤ B) :
    DifferentiableAt ℝ (k ε a.H) r ∧ |k ε a.H r| ≤ a.C*r ∧
      |deriv (k ε a.H) r| ≤ 3*a.C := by
  refine slopes l a.positive.le (a.regular.differentiable (by simp) r) ?_ (a.slope _ l u) ε
  have j := (cube l u (a.cut.contDiff (n:=⊤) |>.differentiable (by simp) r)
    (by rw [abs_of_nonneg a.cut.nonneg]; exact a.cut.le_one)
    (le_refl |deriv a.cut r|) (-1/α)).2.1
  rw [abs_div,abs_neg,abs_one,abs_of_pos a.pos,one_div] at j
  exact j.trans (mul_le_mul_of_nonneg_right a.value (by positivity))

theorem small_g (ε : ℝ) (e : ‖E‖ ≤ B) (p : Space) : |g ε a.H E p| ≤ 1/4 := by
  rcases eq_or_ne p 0 with h|h
  · simp [h,g]
  have l := norm_pos_iff.mpr h
  rcases le_total ‖p‖ a.cut.rOut with u|u
  · have h' : |k ε a.H ‖p‖| ≤ α⁻¹*‖p‖ := by
      have m := mul_le_mul_of_nonneg_left (wr ε l) (mul_nonneg (inv_nonneg.mpr a.pos.le) l.le)
      rw [k,H,abs_mul,abs_mul,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos a.pos,one_div,
        abs_of_nonneg a.cut.nonneg,abs_of_pos (by positivity : 0 < ‖p‖^3),
        abs_of_nonneg (wp _ _)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (inv_nonneg.mpr a.pos.le) a.cut.le_one)
        (pow_nonneg l.le 3)) (wp _ _)).trans ?_
      linarith only [m]
    change |k ε a.H ‖p‖ * ⟪p,E⟫| ≤ _
    rw [abs_mul]
    refine (mul_le_mul h' ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left e l.le)) (abs_nonneg _) (by have := a.pos; positivity)).trans ?_
    refine le_trans ?_ a.small
    convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le u 2)
      (mul_nonneg (inv_nonneg.mpr a.pos.le) ((norm_nonneg E).trans e)) using 1
    ring
  have off := a.cut.zero_of_le_dist
    (show a.cut.rOut ≤ dist ‖p‖ (0:ℝ) by simpa using u)
  simp [g,H,off]

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

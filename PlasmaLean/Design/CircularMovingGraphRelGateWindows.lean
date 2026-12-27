/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateNumber

/-! # Smooth radial windows for relativistic energy transfer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open Real
open scoped ContDiff

namespace Window
variable (M : ℝ) (p : 0 ≤ M)

/-- The fast helium gate is fixed in true kinetic energy (keV). -/
def alphaGate (x : Space) :=
  smoothTransition ((shellK Collision.A x - 1000)/500) *
  smoothTransition ((7000 - shellK Collision.A x)/500)

theorem alphaGate_smooth : ContDiff ℝ ∞ alphaGate := by
  have h := shellK_smooth (show 0 < Collision.A by linarith [Collision.masses.2.2.2.1.1])
  unfold alphaGate
  apply ContDiff.mul
  · exact smoothTransition.contDiff.comp ((h.sub contDiff_const).div_const _)
  exact smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)

theorem alphaGate_off (x : Space) (h : shellK Collision.A x ∉ Ioo 1000 7000) :
    alphaGate x = 0 := by
  unfold alphaGate
  by_cases i : 1000 < shellK Collision.A x
  · have j := le_of_not_gt fun j => h ⟨i,j⟩
    rw [smoothTransition.zero_of_nonpos
      (by linarith : (7000 - shellK Collision.A x)/500 ≤ 0),mul_zero]
  rw [smoothTransition.zero_of_nonpos
    (by linarith : (shellK Collision.A x - 1000)/500 ≤ 0),zero_mul]

def fast (M : ℝ) (p : 0 ≤ M) : Window where
  χ := alphaGate
  meas := alphaGate_smooth.continuous.measurable
  input _ := ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩
  W := Collision.A + 7000
  cut x hx := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    have a : ‖x‖ ≤ √(Collision.A^2+‖x‖^2) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    apply alphaGate_off
    rintro ⟨_,h⟩
    unfold shellK at h
    linarith
  M := M
  mp := p

theorem fast_smooth : ContDiff ℝ ∞ (fast M p).χ := alphaGate_smooth

theorem fast_radial (x y : Space) (h : ‖x‖ = ‖y‖) :
    (fast M p).χ x = (fast M p).χ y := by simp only [fast,alphaGate,shellK,h]

theorem fast_band (x : Space) (h : (fast M p).χ x ≠ 0) :
    shellK Collision.A x ∈ Ioo 1000 7000 := by
  by_contra d
  exact h (alphaGate_off x d)

theorem fast_plateau (x : Space) (h : shellK Collision.A x ∈ Icc 1500 6500) :
    (fast M p).χ x = 1 := by
  change alphaGate x = 1
  obtain ⟨a,b⟩ := h
  unfold alphaGate
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ (shellK Collision.A x - 1000)/500),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ (7000 - shellK Collision.A x)/500),one_mul]

variable (R : ℝ)

/-- Using squared momentum gives smoothness also at zero. -/
def outerGate (x : Space) := smoothTransition (1+(max R 0)^2 - ‖x‖^2)

theorem outerGate_smooth : ContDiff ℝ ∞ (outerGate R) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

def outer (M : ℝ) (p : 0 ≤ M) (R : ℝ) : Window where
  χ := outerGate R
  meas := (outerGate_smooth R).continuous.measurable
  input _ := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  W := 2*max R 0+1
  cut x hx := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    apply smoothTransition.zero_of_nonpos
    have a := le_max_right R 0
    nlinarith [sq_nonneg (max R 0)]
  M := M
  mp := p

theorem outer_smooth : ContDiff ℝ ∞ (outer M p R).χ := outerGate_smooth R

theorem outer_radial (x y : Space) (h : ‖x‖ = ‖y‖) :
    (outer M p R).χ x = (outer M p R).χ y := by simp only [outer,outerGate,h]

theorem outer_plateau (x : Space) (h : ‖x‖ ≤ R) : (outer M p R).χ x = 1 := by
  apply smoothTransition.one_of_one_le
  have a := h.trans (le_max_left R 0)
  nlinarith [norm_nonneg x]

theorem outer_off (r : 0 ≤ R) (x : Space) (h : 2*R+1 ≤ ‖x‖) :
    (outer M p R).χ x = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [max_eq_left r]
  nlinarith [sq_nonneg R]

theorem fast_le_outer (h : (fast M p).W ≤ R) (x : Space) :
    (fast M p).χ x ≤ (outer M p R).χ x := by
  by_cases a : x ∈ closedBall 0 (fast M p).W
  · rw [outer_plateau M p R x ((mem_closedBall_zero_iff.mp a).trans h)]
    exact ((fast M p).input x).2
  rw [(fast M p).cut _ a]
  exact ((outer M p R).input x).1

theorem number_mono (w v : Window) (b : Calibrated) (m : w.M = v.M)
    (h : ∀ x, w.χ x ≤ v.χ x) (i : Fin 6) (u : Cell) :
    w.number i u ≤ v.number i u := by
  rw [← w.reset_count b.ash i i,← v.reset_count b.ash i i]
  apply integral_mono_ae ((w.reset b.ash i i).take_int u) ((v.reset b.ash i i).take_int u)
  filter_upwards [clip_box v.mp u] with y hy
  change place i w.χ y * clip w.M u y ≤ place i v.χ y * clip v.M u y
  rw [m]
  apply mul_le_mul_of_nonneg_right _ hy.1
  by_cases e : y.1 = i
  · simpa [place,e] using h y.2
  simp [place,e]

theorem fast_number_le_outer (h : (fast M p).W ≤ R) (b : Calibrated) (i : Fin 6) (u : Cell) :
    (fast M p).number i u ≤ (outer M p R).number i u :=
  number_mono (fast M p) (outer M p R) b rfl (fast_le_outer M p R h) i u

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

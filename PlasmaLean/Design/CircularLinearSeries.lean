/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLinearModes

/-! # The linearized translated-graph equation for summable Fourier series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

/-- Positive frequencies with real part taken at evaluation. The constant
is supplied separately, so cosine and sine coefficients are independent. -/
def series (a : ℕ → ℂ) (x : ℝ) := ∑' i : ℕ, (a (i+1)*wave (i+1) x).re

def SummableWaves (a : ℕ → ℂ) := Summable (fun i : ℕ => ‖a (i+1)‖)

theorem SummableWaves.eval {a : ℕ → ℂ} (ha : SummableWaves a) (x : ℝ) :
    Summable (fun i : ℕ => (a (i+1)*wave (i+1) x).re) := by
  apply Summable.of_norm_bounded ha
  intro i
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one])

theorem SummableWaves.cont {a : ℕ → ℂ} (ha : SummableWaves a) :
    Continuous (series a) := by
  unfold series
  apply continuous_tsum (u := fun i : ℕ => ‖a (i+1)‖) _ ha
  · intro i x
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one])
  · intro i
    unfold wave
    fun_prop

theorem series_period (a : ℕ → ℂ) : Function.Periodic (series a) (2*π) := by
  intro x
  unfold series
  apply tsum_congr
  intro i
  have e : wave (i+1) (2*π) = 1 := by
    unfold wave
    push_cast
    rw [mul_assoc,← Nat.cast_add_one,Complex.exp_natCast_mul]
    simp [Complex.exp_two_pi_mul_I]
  rw [wave_add,e,mul_one]

variable {τ s r : ℝ}

theorem solve_series (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (a b : ℕ → ℂ) (ha : SummableWaves a) (hb : SummableWaves b)
    (hv : Summable fun i : ℕ => cost τ (i+1)*‖b (i+1)‖)
    (hu : Summable fun i : ℕ => cost τ (i+1)*(‖a (i+1)‖+|τ| *(cost τ (i+1)*‖b (i+1)‖)))
    (a₀ b₀ : ℝ) :
    let U := series (horizontal τ s r a b)
    let V := fun x => series (vertical τ s r b) x - a₀/τ
    Continuous (series a) ∧ Continuous (series b) ∧ Continuous U ∧ Continuous V ∧ Function.Periodic U (2*π) ∧ Function.Periodic V (2*π) ∧
    ∀ x, U (x+shift τ s r) - U x = s^2 * (τ * V x + (a₀ + series a x)) ∧
      V (x+shift τ s r) - V x = s^2 * ((b₀ + series b x) - b₀) := by
  have v : SummableWaves (vertical τ s r b) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => (mode_bounds hf ht hs (Nat.succ_pos i) a b).1) hv
  have u : SummableWaves (horizontal τ s r a b) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => (mode_bounds hf ht hs (Nat.succ_pos i) a b).2) hu
  refine ⟨ha.cont,hb.cont,u.cont,v.cont.sub continuous_const,series_period _,
    fun x => congrArg (· - a₀/τ) (series_period _ x),?_⟩
  intro x
  constructor
  · have const : τ * (series (vertical τ s r b) x - a₀/τ) + (a₀+series a x) =
        series a x + τ * series (vertical τ s r b) x := by field_simp; ring
    dsimp only
    rw [const]
    unfold series
    rw [← (u.eval _).tsum_sub (u.eval _),← tsum_mul_left,
      ← (ha.eval _).tsum_add ((v.eval _).mul_left τ),← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold horizontal
    rw [mode_eq hf ht hs (Nat.succ_pos i),add_mul,mul_assoc,Complex.add_re,
      Complex.re_ofReal_mul]
  · dsimp only
    rw [sub_sub_sub_cancel_right,add_sub_cancel_left]
    unfold series
    rw [← (v.eval _).tsum_sub (v.eval _),← tsum_mul_left]
    exact tsum_congr fun i => mode_eq hf ht hs (Nat.succ_pos i) _ _

end CircleEquation
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportSecond

/-! # Uniform constants in the triangular transport estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace Scale

def C₁ (γ : ℝ) := 1769472 / γ
def Cr (γ M : ℝ) := 1 + M * C₁ γ
def Cβ (γ M m : ℝ) := Cr γ M / m
def C₂ (γ M m : ℝ) := Cr γ M + Cβ γ M m * M

/-- A common constant independent of strip loss and residual size. -/
def C (γ M m : ℝ) := C₁ γ + Cβ γ M m + 884736 * (C₂ γ M m / γ)

variable (p : Scale)

theorem C_pos : 0 < C p.γ p.M p.m := by
  have := p.hp
  have := p.hM
  have := p.hm
  unfold C C₂ Cβ Cr C₁
  positivity

private theorem factors :
    C₁ p.γ ≤ C p.γ p.M p.m ∧ Cβ p.γ p.M p.m ≤ C p.γ p.M p.m ∧
    55296 * (C₂ p.γ p.M p.m / p.γ) ≤ C p.γ p.M p.m ∧
    884736 * (C₂ p.γ p.M p.m / p.γ) ≤ C p.γ p.M p.m := by
  have := p.hp
  have := p.hm
  have := p.hM
  have a : 0 ≤ C₁ p.γ := by unfold C₁; positivity
  have b : 0 ≤ Cβ p.γ p.M p.m := by unfold Cβ Cr; positivity
  have c : 0 ≤ C₂ p.γ p.M p.m / p.γ := by unfold C₂ Cr; positivity
  unfold C
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem slope_first_eq : p.slope p.first = C₁ p.γ * p.e / p.σ^6 := by
  unfold slope first C₁
  ring

private theorem enlarge {u v : ℝ} (n : ℕ) (h : u ≤ v) :
    u * p.e / p.σ^n ≤ v * p.e / p.σ^n :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h p.he) (pow_nonneg p.hs.le n)

theorem slope_first_le : p.slope p.first ≤ C p.γ p.M p.m * p.e / p.σ^6 :=
  p.slope_first_eq.trans_le (p.enlarge 6 p.factors.1)

private theorem raw_le : p.raw ≤ Cr p.γ p.M * p.e / p.σ^6 := by
  have e : p.e ≤ p.e / p.σ^6 :=
    (le_div_iff₀ (pow_pos p.hs 6)).mpr
      (mul_le_of_le_one_right p.he (pow_le_one₀ p.hs.le p.hu))
  rw [raw, p.slope_first_eq, Cr]
  exact (add_le_add_left e _).trans_eq (by ring)

private theorem beta_aux : p.beta ≤ Cβ p.γ p.M p.m * p.e / p.σ^6 := by
  unfold beta Cβ
  exact (div_le_div_of_nonneg_right p.raw_le p.hm.le).trans_eq (by ring)

theorem beta_le : p.beta ≤ C p.γ p.M p.m * p.e / p.σ^6 :=
  p.beta_aux.trans (p.enlarge 6 p.factors.2.1)

private theorem second_le : p.second ≤ C₂ p.γ p.M p.m * p.e / p.σ^6 := by
  unfold second C₂
  exact (add_le_add p.raw_le (mul_le_mul_of_nonneg_right p.beta_aux p.hM)).trans_eq (by ring)

theorem value_second_le : p.value p.second ≤ C p.γ p.M p.m * p.e / p.σ^11 := by
  have := p.hp
  have := p.hs
  refine le_trans ?_ (p.enlarge 11 p.factors.2.2.1)
  calc
    _ ≤ p.value (C₂ p.γ p.M p.m * p.e / p.σ^6) := by unfold value; gcongr; exact p.second_le
    _ = _ := by unfold value; rw [show 11 = 6+5 by rfl, pow_add]; ring

theorem slope_second_le : p.slope p.second ≤ C p.γ p.M p.m * p.e / p.σ^12 := by
  have := p.hp
  have := p.hs
  refine le_trans ?_ (p.enlarge 12 p.factors.2.2.2)
  calc
    _ ≤ p.slope (C₂ p.γ p.M p.m * p.e / p.σ^6) := by unfold slope; gcongr; exact p.second_le
    _ = _ := by unfold slope; rw [show 12 = 6+6 by rfl, pow_add]; ring

end Scale
end PlasmaLean.Circular.CoilControl.Newton

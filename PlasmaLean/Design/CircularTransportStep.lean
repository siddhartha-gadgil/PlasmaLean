/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportScale

/-! # A common norm bound for the angular Newton correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

def size (p : Scale) := Scale.C p.γ p.M p.m * p.e / p.σ^12

theorem Scale.one_le_C (p : Scale) : 1 ≤ Scale.C p.γ p.M p.m := by
  have := p.hp
  have := p.hm
  have := p.hM
  have a : 1 ≤ C₁ p.γ := (le_div_iff₀ p.hp).mpr (by linarith [p.hg])
  have b : 0 ≤ Cβ p.γ p.M p.m := by unfold Cβ Cr C₁; positivity
  have c : 0 ≤ C₂ p.γ p.M p.m / p.γ := by unfold C₂ Cr C₁; positivity
  unfold C
  linarith

theorem Scale.e_le_size (p : Scale) : p.e ≤ size p :=
  (le_div_iff₀ (pow_pos p.hs 12)).mpr
    ((mul_le_of_le_one_right p.he (pow_le_one₀ p.hs.le p.hu)).trans
      (le_mul_of_one_le_left p.he p.one_le_C))

theorem Scale.to_size (p : Scale) {n : ℕ} (hn : n ≤ 12) :
    Scale.C p.γ p.M p.m * p.e / p.σ^n ≤ size p :=
  div_le_div_of_nonneg_left (mul_nonneg p.C_pos.le p.he) (pow_pos p.hs 12)
    (pow_le_pow_of_le_one p.hs.le p.hu hn)

theorem step_bound {p : Scale} {b : Sources} (h : b.Valid p) {z : Angles}
    (hz : z ∈ strip (p.s-p.σ-p.σ)) :
    let d := b.step p.ω z
    ‖d.ξ‖ ≤ size p ∧ ‖d.ξa‖ ≤ size p ∧ ‖d.ξu‖ ≤ size p ∧
    ‖d.va‖ ≤ size p ∧ ‖d.vu‖ ≤ size p ∧ ‖d.β‖ ≤ size p ∧
    ‖d.κ‖ ≤ (1+|p.ω|)*size p := by
  have mid : z ∈ strip (p.s-p.σ) :=
    ⟨hz.1.trans_le (sub_le_self _ p.hs.le), hz.2.trans_le (sub_le_self _ p.hs.le)⟩
  have xi := (h.winding.2.2.2 z hz).2.trans p.slope_second_le
  have v := ((h.energy.2.2.2 z mid).2.trans p.slope_first_le).trans (p.to_size (by norm_num))
  have beta := p.beta_le.trans (p.to_size (by norm_num))
  have apply_unit {D : Angles →L[ℂ] ℂ} (le : ‖D‖ ≤ size p) (u : Angles) (hu : ‖u‖ = 1) :
      ‖D u‖ ≤ size p := by
    simpa only [hu, mul_one] using D.le_of_opNorm_le le u
  have a : ‖((1,0) : Angles)‖ = 1 := by simp [Prod.norm_def]
  have u : ‖((0,1) : Angles)‖ = 1 := by simp [Prod.norm_def]
  refine ⟨((h.winding.1.bound z hz).trans p.value_second_le).trans (p.to_size (by norm_num)),
    apply_unit xi _ a, apply_unit xi _ u, apply_unit v _ a, apply_unit v _ u,
    h.beta.trans beta, h.kappa.trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add p.e_le_size (mul_le_mul_of_nonneg_left beta (abs_nonneg _))

end PlasmaLean.Circular.CoilControl.Newton

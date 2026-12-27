/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionCenter
public import PlasmaLean.Design.CircularMovingGraphRelCollisionFlux

/-! # Physical lab momenta and alpha energy in the D–T collision -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

namespace Incident

variable (i : Incident)

/-- Center-frame helium momentum for a unit emission direction. -/
def w (ω : Space) := kstar i.W • ω

/-- Helium three-momentum in the laboratory. -/
def alpha (ω : Space) := i.frame.momentum (h i.W) (i.w ω)

/-- Neutron three-momentum in the laboratory. -/
def neutron (ω : Space) := i.frame.momentum (i.W-h i.W) (-i.w ω)

/-- Physical kinetic energy of the helium product. -/
def alphaK (ω : Space) := H A (i.alpha ω)-A

/-- Physical kinetic energy of the neutron product. -/
def neutronK (ω : Space) := H N (i.neutron ω)-N

/-- Candidate angular mean of the helium kinetic energy. -/
def alphaMean := h i.W-A + h i.W/i.W*(i.I-i.E)

/-- The emitted center momentum has exactly the required magnitude. -/
theorem w_norm {ω : Space} (u : ‖ω‖ = 1) : ‖i.w ω‖ = kstar i.W := by
  rw [w,norm_smul,u,mul_one,kstar,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Both boosted time components agree with the exact positive lab mass shells. -/
theorem shells (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.frame.energy (h i.W) (i.w ω) = H A (i.alpha ω) ∧
    i.frame.energy (i.W-h i.W) (-i.w ω) = H N (i.neutron ω) := by
  obtain ⟨p,q,e,f⟩ := i.center_shells a
  exact ⟨i.frame.on_shell positive.2.2.1 p (by rw [i.w_norm u,e]),
    i.frame.on_shell positive.2.2.2 q (by rw [norm_neg,i.w_norm u,f])⟩

/-- Exact physical four-momentum conservation for the two daughters. -/
theorem four_momentum (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.alpha ω + i.neutron ω = i.pD+i.pT ∧
    H A (i.alpha ω) + H N (i.neutron ω) = H D i.pD + H T i.pT := by
  rw [← (i.shells a u).1,← (i.shells a u).2,← i.lab_eq]
  exact i.frame.conserve (h i.W) (i.w ω)

/-- Both kinetic birth energies sum to the literal central release plus the true
incident kinetic loss, with no adjustment to either daughter mass. -/
theorem kinetic_sum (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.alphaK ω + i.neutronK ω = Q+i.I := by
  have q := (i.four_momentum a u).2
  rw [← i.lab_eq,lab] at q
  rw [alphaK,neutronK]
  linarith only [q,mass_defect]

/-- The dependence of helium lab energy on emission direction is affine. -/
theorem alpha_formula (a : i.Accepted) {ω : Space} (u : ‖ω‖ = 1) :
    i.alphaK ω = i.alphaMean + (kstar i.W/i.W)*⟪i.P,ω⟫ := by
  have p := i.W_pos
  rw [alphaK,← (i.shells a u).1,alphaMean]
  change (i.lab*h i.W+⟪i.P,i.w ω⟫)/i.W-A = _
  rw [w,real_inner_smul_right,lab,E]
  field_simp
  ring

/-- Isotropic emission has this mean. Only the vanishing first moment of the
probability law on directions is needed. -/
theorem mean_identity (a : i.Accepted) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ω : X → Space} (j : Integrable ω μ)
    (unit : ∀ᵐ x ∂μ, ‖ω x‖ = 1) (zero : (∫ x, ω x ∂μ) = 0) :
    (∫ x, i.alphaK (ω x) ∂μ) = i.alphaMean := by
  have v := (j.const_inner (𝕜 := ℝ) i.P).const_mul (kstar i.W/i.W)
  calc
    _ = ∫ x, i.alphaMean + (kstar i.W/i.W)*⟪i.P,ω x⟫ ∂μ :=
      integral_congr_ae (unit.mono fun _ hx => i.alpha_formula a hx)
    _ = _ := by
      rw [integral_add (integrable_const _) v,integral_const_mul,integral_inner j,
        zero,inner_zero_right,mul_zero,add_zero,integral_const,probReal_univ,one_smul]

/-- Total lab momentum in terms of the center-motion energy. -/
theorem momentum_sq : ‖i.P‖^2 = (i.I-i.E)*(i.lab+i.W) := by
  have q := i.W_shell
  unfold E lab at *
  linarith only [q]

/-- Quantitative lab momentum bound with the correct square-root dependence. -/
theorem momentum_bound : ‖i.P‖ ≤ 3070*Real.sqrt (i.I-i.E) := by
  have l : i.lab+i.W ≤ 3070^2 := by
    have q := i.W_upper
    unfold lab at q ⊢
    linarith only [q,masses.2.2.1.2,i.lab_bounds.1.2]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [i.momentum_sq,mul_pow,Real.sq_sqrt i.center.2.2.1,mul_comm]
  exact mul_le_mul_of_nonneg_right l i.center.2.2.1

/-- Accepted momenta lie strictly inside the compact ball used in the boost map. -/
theorem momentum_cap : ‖i.P‖ < 62000 := by
  have q : Real.sqrt (i.I-i.E) ≤ 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [i.center.2.2.2]⟩
  linarith only [i.momentum_bound,q]

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

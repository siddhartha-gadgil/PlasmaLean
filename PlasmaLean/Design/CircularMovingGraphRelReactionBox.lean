/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionLoss

/-! # Positivity and separate fuel and product ceilings for the shifted reaction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} (P : Parameters)

/-- The net reaction has one common loss rate and a uniform upper bound.
Both constants use the fixed fuel ceiling alone. -/
theorem net_bounds : ∃ N : ℝ, 0 ≤ N ∧ ∀ {r : ℝ≥0∞} {u : Fiber r},
    (∀ᵐ z ∂Flight.Species.μ, 0 ≤ u z) →
    ∀ᵐ z ∂Flight.Species.μ, net P u z ∈ Icc (-(P.loss * u z)) N := by
  obtain ⟨A,a,v⟩ := outlet_alpha.box P
  obtain ⟨B,b,w⟩ := outlet_neutron.box P
  refine ⟨max A B,a.trans (le_max_left _ _),?_⟩
  intro r u h
  obtain ⟨d,t⟩ := losses P h
  apply all_species_ae
  intro i
  filter_upwards [species_ae h i,d,t,v u,w u] with x p d₁ t₁ v₁ w₁
  have q := neg_nonpos.mpr (mul_nonneg P.nonneg.2.2.1 p)
  have n := a.trans (le_max_left A B)
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := net_slots P u x
  fin_cases i
  · change net P u (0,x) ∈ Icc _ _
    rw [e₀]
    exact ⟨neg_le_neg d₁.2,(neg_nonpos.mpr d₁.1).trans n⟩
  · change net P u (1,x) ∈ Icc _ _
    rw [e₁]
    exact ⟨neg_le_neg t₁.2,(neg_nonpos.mpr t₁.1).trans n⟩
  · change net P u (2,x) ∈ Icc _ _
    rw [e₂]
    exact ⟨q,n⟩
  · change net P u (3,x) ∈ Icc _ _
    rw [e₃]
    exact ⟨q,n⟩
  · change net P u (4,x) ∈ Icc _ _
    rw [e₄]
    exact ⟨q.trans v₁.1,v₁.2.trans (le_max_left _ _)⟩
  · change net P u (5,x) ∈ Icc _ _
    rw [e₅]
    exact ⟨q.trans w₁.1,w₁.2.trans (le_max_right _ _)⟩

variable [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p)

/-- Multiplication by the common activation is pointwise almost everywhere. -/
theorem activated_ae (t : ℝ) (u : Fiber p) :
    ⇑(activated P hp θ t u) =ᵐ[Flight.Species.μ] fun z => θ.value t u * net P u z := by
  filter_upwards [Lp.coeFn_smul (θ.value t u) (raw P hp u),raw_ae P hp u] with z e r
  rw [activated,e,Pi.smul_apply,smul_eq_mul,r]

/-- The pointwise shifted fiber formula. -/
theorem shifted_ae (ρ t : ℝ) (u : Fiber p) :
    ⇑(shifted P hp θ ρ t u) =ᵐ[Flight.Species.μ]
      fun z => ρ * u z + θ.value t u * net P u z := by
  filter_upwards [Lp.coeFn_add (ρ • u) (activated P hp θ t u),
    Lp.coeFn_smul ρ u,activated_ae P hp θ t u] with z f e r
  rw [shifted,f,Pi.add_apply,e,Pi.smul_apply,smul_eq_mul,r]

/-- Under a shift at least as large as the uniform hazard, the shifted map
is nonnegative and grows by at most an additive constant independent of the
current box height, time and activation. -/
theorem shifted_box : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r = 1 ∨ r = 2) (a : Activation r)
      {ρ : ℝ}, P.loss ≤ ρ → ∀ (t : ℝ) {M : ℝ} {u : Fiber r},
        Mild.Box M u → Mild.Box (ρ*M+N) (shifted P hr a ρ t u) := by
  obtain ⟨N,n,v⟩ := net_bounds P
  refine ⟨N,n,?_⟩
  intro r _ hr a ρ h t M u b
  have j := a.bound t u
  have d := P.nonneg.2.2.1.trans h
  have g := v (u := u) (Eventually.mono b (fun _ f => f.1))
  filter_upwards [b,g,shifted_ae P hr a ρ t u] with z f l e
  rw [e]
  constructor
  · have w := mul_le_mul_of_nonneg_left l.1 j.1
    rw [mul_neg] at w
    have y := (mul_le_of_le_one_left (mul_nonneg P.nonneg.2.2.1 f.1) j.2).trans
      (mul_le_mul_of_nonneg_right h f.1)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_neg y).trans w)
  · exact add_le_add (mul_le_mul_of_nonneg_left f.2 d)
      ((mul_le_mul_of_nonneg_left l.2 j.1).trans (mul_le_of_le_one_left n j.2))

/-- A sharper estimate on the fuel slots prevents growth of their phase
ceilings in a positive mild iteration with matching loss. -/
theorem shifted_fuels (ρ t : ℝ) (u : Fiber p) (i : Fin 6) (f : i = 0 ∨ i = 1) :
    ∀ᵐ x, shifted P hp θ ρ t u (i,x) ≤ ρ * u (i,x) := by
  filter_upwards [species_ae (shifted_ae P hp θ ρ t u) i] with x e
  rw [e]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (θ.bound t u).1 ?_)
  rcases f with rfl | rfl
  · rw [(net_slots P u x).1]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg
  · rw [(net_slots P u x).2.1]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

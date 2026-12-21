/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNestedCores

/-! # All-time magnetic and finite thermal confinement in common nested regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


open PhaseData Contract Forms

/-- Two separated tori, fixed before the species and observation horizon,
satisfy embedded C1 in the same field as both local band contracts. -/
theorem confined_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (U v V u : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ 0 < a ∧
      IrrationalTorus p U v ι ∧ IrrationalTorus p V u κ ∧
      NoRescaling p U v ∧ NoRescaling p V u ∧
      IsLeast (range (torusRadius U v)) a ∧ IsLeast (range (torusRadius V u)) b ∧
      (∀ x, torusRadius U v x < b/2) ∧ (∀ x, torusRadius V u x < ε) ∧
      Disjoint (range (torusMap U v)) (range (torusMap V u)) ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) U v V u a b ε) ∧
      ∀ m₁ m₂ α β M : ℝ, 0 < m₁ → 0 < m₂ → α ∈ Ioo 0 1 → β ∈ Ioo 0 1 → 0 < M →
        let r := α*a
        let w := β*r
        ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
        ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
          ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
            ∃ P : ℝ, 0 < P ∧
            ∀ q₁ q₂ T₁ T₂ : ℝ, q₁ ≠ 0 → q₂ ≠ 0 → 0 < T₁ → 0 < T₂ → ∀ N : ℕ, 0 < N →
              let t := N*P
              ∀ᶠ L : ℝ in atTop,
                VacuumField domain (L • target p) ∧
                (∀ μ₀ φ ψ : ℝ, 0 < μ₀ → EmbeddedCurrentFreeTransform μ₀ (L • target p)
                  {⟨U,v,ι,φ⟩,⟨V,u,κ,ψ⟩} 0 (1/3)) ∧
                CoreBand (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) U v ∧
                CoreBand (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) U v ∧
                PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L ∧
                BounceCap (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) P w ∧
                BounceCap (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) P w ∧
                WidthBound (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) w ∧
                WidthBound (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) w := by
  obtain ⟨p,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,pair⟩ := joint_construction ε he
  have cores (L : ℝ) (hl : 0 < L) := nested_cores hh i o ap am bm lo hi small hl
  refine ⟨p,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,cores,?_⟩
  intro m₁ m₂ α β M h₁ h₂ hα hβ hM r w
  have le : w ≤ a := (mul_le_of_le_one_left (mul_pos hα.1 ap).le hβ.2.le).trans
    (mul_le_of_le_one_left ap.le hα.2.le)
  obtain ⟨R,d,rp,dp,cap,win⟩ := pair m₁ m₂ α β M h₁ h₂ hα hβ hM
  refine ⟨R,d,rp,dp,cap,?_⟩
  intro R' d' rp' rad dp' wid e₀ e₁ ep lt limit
  obtain ⟨P,pp,times⟩ := win R' d' rp' rad dp' wid e₀ e₁ ep lt limit
  refine ⟨P,pp,?_⟩
  intro q₁ q₂ T₁ T₂ nq₁ nq₂ tp₁ tp₂ N hn
  filter_upwards [times q₁ q₂ T₁ T₂ nq₁ nq₂ tp₁ tp₂ N hn] with L both
  obtain ⟨vac,c1,atL,ref₁,ref₂,w₁,w₂⟩ := both
  have inside := (cores L atL.1).inner
  exact ⟨vac,c1,w₁.core_band inside le,w₂.core_band inside le,atL,ref₁,ref₂,w₁,w₂⟩

end PlasmaLean.Circular.Construction.Flow

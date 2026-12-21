/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTorusConstruction
public import PlasmaLean.Design.CircularPressureObstruction

/-! # Embedded current-free transform and finite thermal confinement together -/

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
theorem joint_construction (ε : ℝ) (he : 0 < ε) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (U v V u : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ 0 < a ∧
      IrrationalTorus p U v ι ∧ IrrationalTorus p V u κ ∧
      NoRescaling p U v ∧ NoRescaling p V u ∧
      IsLeast (range (torusRadius U v)) a ∧ IsLeast (range (torusRadius V u)) b ∧
      (∀ x, torusRadius U v x < b/2) ∧ (∀ x, torusRadius V u x < ε) ∧
      Disjoint (range (torusMap U v)) (range (torusMap V u)) ∧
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
                PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L ∧
                BounceCap (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) P w ∧
                BounceCap (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) P w ∧
                WidthBound (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) w ∧
                WidthBound (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) w := by
  obtain ⟨θ,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := separated_torus_construction
  obtain ⟨_,_,hh,hp,_,_,_,⟨F⟩,all⟩ := sel 0
  obtain ⟨_,_,_,_,bounds⟩ := all F
  obtain ⟨η,ep,gap⟩ := mirror_gap hh hp
  obtain ⟨a,ap,⟨U,v,V,u,ι,κ,b,inner,outer,c1,am,bm,lo,hi,disj⟩,pair⟩ := bounds (min ε η) (lt_min he ep)
  have small := (lt_min_iff.mp (hi (0,0))).2
  have below : b < η := lt_of_le_of_lt (bm.2 (mem_range_self (0,0))) small
  have ni := no_rescaling (gap inner (fun x => (lo x).trans (by linarith)))
  have no := no_rescaling (gap outer (fun x => (lt_min_iff.mp (hi x)).2))
  refine ⟨_,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,inner,outer,ni,no,am,bm,lo,
    fun x => (lt_min_iff.mp (hi x)).1,disj,?_⟩
  intro m₁ m₂ α β M h₁ h₂ hα hβ hM r w
  obtain ⟨R,d,rp,dp,cap,win⟩ := pair m₁ m₂ α β M h₁ h₂ hα hβ hM
  refine ⟨R,d,rp,dp,cap,?_⟩
  intro R' d' rp' rad dp' wid e₀ e₁ ep lt le
  obtain ⟨P,pp,times⟩ := win R' d' rp' rad dp' wid e₀ e₁ ep lt le
  refine ⟨P,pp,?_⟩
  intro q₁ q₂ T₁ T₂ nq₁ nq₂ tp₁ tp₂ N hn t
  have ht : 0 < t := mul_pos (by exact_mod_cast hn) pp
  filter_upwards [times q₁ q₂ T₁ T₂ t nq₁ nq₂ tp₁ tp₂ ht] with L both
  exact ⟨both.1.2.1,fun μ₀ φ ψ μp => c1 μ₀ L φ ψ μp both.1.1,both⟩

end PlasmaLean.Circular.Construction.Flow

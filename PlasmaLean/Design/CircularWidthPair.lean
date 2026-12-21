/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularOrbitWidth
public import PlasmaLean.Design.CircularMagneticRadius

/-! # Thermal orbit widths relative to a magnetic boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- The excursion allowance is a prescribed fraction of the magnetic
radius. A second fraction bounds the actual radial spread relative
to that allowance on every subinterval. -/
def WidthPair (p : Poly) (θ a : ℝ) : Prop :=
  ∀ m₁ m₂ α β M : ℝ, 0 < m₁ → 0 < m₂ → α ∈ Ioo 0 1 → β ∈ Ioo 0 1 → 0 < M →
    let r := α*a
    let w := β*r
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
    ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
      ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
        ∃ P : ℝ, 0 < P ∧
        ∀ q₁ q₂ T₁ T₂ t : ℝ, q₁ ≠ 0 → q₂ ≠ 0 → 0 < T₁ → 0 < T₂ → 0 < t →
          ∀ᶠ L : ℝ in atTop,
            PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L ∧
            BounceCap (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) P w ∧
            BounceCap (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) P w ∧
            WidthBound (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) w ∧
            WidthBound (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) w

theorem width_pair (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {a : ℝ} (ha : 0 < a) : WidthPair p θ a := by
  intro m₁ m₂ α β M h₁ h₂ hα hβ hM r w
  have hr : 0 < r := mul_pos hα.1 ha
  have hw : 0 < w := mul_pos hβ.1 hr
  obtain ⟨R,d,rp,dp,cap,pair⟩ := D.thermal_pair hh hp h m₁ m₂ r w M h₁ h₂ hr hw hM
  obtain ⟨R₁,d₁,rp₁,dp₁,_,one⟩ := D.width_law hh hp h h₁ hw hM
  obtain ⟨R₂,d₂,rp₂,dp₂,_,two⟩ := D.width_law hh hp h h₂ hw hM
  refine ⟨min R (min R₁ R₂),min d (min d₁ d₂),lt_min rp (lt_min rp₁ rp₂),
    lt_min dp (lt_min dp₁ dp₂),(min_le_left _ _).trans_lt cap,?_⟩
  intro R' d' rp' rad dp' wid e₀ e₁ ep lt le
  rw [le_min_iff,le_min_iff] at rad wid
  obtain ⟨P,pos,per⟩ := pair R' d' rp' rad.1 dp' wid.1 e₀ e₁ ep lt le
  refine ⟨P,pos,?_⟩
  intro q₁ q₂ T₁ T₂ t nq₁ nq₂ tp₁ tp₂ ht
  filter_upwards [per q₁ q₂ T₁ T₂ t nq₁ nq₂ tp₁ tp₂ ht,
    one R' d' rp' rad.2.1 dp' wid.2.1 e₀ e₁ ep lt le q₁ T₁ t r nq₁ ht,
    two R' d' rp' rad.2.2 dp' wid.2.2 e₀ e₁ ep lt le q₂ T₂ t r nq₂ ht] with L both i j
  exact ⟨both.1,both.2.1,both.2.2,i,j⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData

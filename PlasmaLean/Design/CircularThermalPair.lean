/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeriodWindow

/-! # Joint two-species bands measured in reference bounce periods -/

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

/-- The spatial and rescaled pitch widths work for all finite observation
times. A common upper bound for the two reference periods is fixed before
the number of periods, charges, temperatures or amplitude are chosen. -/
def ThermalPair (p : Poly) (θ : ℝ) : Prop :=
  ∀ m₁ m₂ r w M : ℝ, 0 < m₁ → 0 < m₂ → 0 < r → 0 < w → 0 < M →
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
    ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
      ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
        ∃ P : ℝ, 0 < P ∧
        ∀ q₁ q₂ T₁ T₂ t : ℝ, q₁ ≠ 0 → q₂ ≠ 0 → 0 < T₁ → 0 < T₂ → 0 < t →
          ∀ᶠ L : ℝ in atTop,
            PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L ∧
            BounceCap (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) P w ∧
            BounceCap (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) P w

/-- Take any positive multiple of the common bound P for the horizon t.
The amplitude threshold may depend on that multiple. -/
theorem thermal_pair (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon) :
    ThermalPair p θ := by
  intro m₁ m₂ r w M h₁ h₂ hr hw hM
  obtain ⟨R,d,rp,dp,cap,pair⟩ := D.pair_law hh hp h m₁ m₂ r M h₁ h₂ hr hM
  obtain ⟨R₁,d₁,rp₁,dp₁,_,one⟩ := D.period_window hh hp h₁ hw
  obtain ⟨R₂,d₂,rp₂,dp₂,_,two⟩ := D.period_window hh hp h₂ hw
  refine ⟨min R (min R₁ R₂),min d (min d₁ d₂),lt_min rp (lt_min rp₁ rp₂),
    lt_min dp (lt_min dp₁ dp₂),(min_le_left _ _).trans_lt cap,?_⟩
  intro R' d' rp' rad dp' wid e₀ e₁ ep lt le
  rw [le_min_iff,le_min_iff] at rad wid
  obtain ⟨P₁,pos,per₁⟩ := one R' d' rad.2.1 dp' wid.2.1 e₀ e₁ ep
  obtain ⟨P₂,_,per₂⟩ := two R' d' rad.2.2 dp' wid.2.2 e₀ e₁ ep
  refine ⟨max P₁ P₂,pos.trans_le (le_max_left _ _),?_⟩
  intro q₁ q₂ T₁ T₂ t nq₁ nq₂ tp₁ tp₂ ht
  filter_upwards [pair R' d' rp' rad.1 dp' wid.1 e₀ e₁ ep lt le q₁ q₂ T₁ T₂ t
    nq₁ nq₂ tp₁ tp₂ ht] with L both
  exact ⟨both,fun b hb => (per₁ L q₁ T₁ t r both.1 b hb).mono (le_max_left _ _),
    fun b hb => (per₂ L q₂ T₂ t r both.1 b hb).mono (le_max_right _ _)⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData

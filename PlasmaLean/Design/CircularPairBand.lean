/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindowBand

/-! # Two species in a single field at fixed charges and prescribed times -/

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

/-- At the chosen amplitude a single vacuum field satisfies both
species specifications and has exactly the original magnetic-line slopes. -/
def PairAt (p : Poly) (θ m₁ m₂ q₁ q₂ T₁ T₂ r t R d e₀ e₁ L : ℝ) : Prop :=
  0 < L ∧ VacuumField domain (L • target p) ∧
  (∀ s z, angularSpeed (L • target p) s z = speed p s z) ∧
  BandContract (windowSpec p θ L m₁ q₁ T₁ r t R d e₀ e₁) (L • target p) ∧
  BandContract (windowSpec p θ L m₂ q₂ T₂ r t R d e₀ e₁) (L • target p)

/-- The common widths are independent of charge, temperature, duration
and field amplitude. The two masses can be different. -/
def PairLaw (p : Poly) (θ : ℝ) : Prop :=
  ∀ m₁ m₂ r M : ℝ, 0 < m₁ → 0 < m₂ → 0 < r → 0 < M →
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
    ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
      ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
        ∀ q₁ q₂ T₁ T₂ t : ℝ, q₁ ≠ 0 → q₂ ≠ 0 → 0 < T₁ → 0 < T₂ → 0 < t →
          ∀ᶠ L : ℝ in atTop, PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L

theorem pair_law (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon) :
    PairLaw p θ := by
  intro m₁ m₂ r M h₁ h₂ hr hM
  obtain ⟨R₁,d₁,rp₁,dp₁,cap₁,one⟩ := D.window_law hh hp h h₁ hr hM
  obtain ⟨R₂,d₂,rp₂,dp₂,_,two⟩ := D.window_law hh hp h h₂ hr hM
  refine ⟨min R₁ R₂,min d₁ d₂,lt_min rp₁ rp₂,lt_min dp₁ dp₂,
    (min_le_left _ _).trans_lt cap₁,?_⟩
  intro R d rp rad dp wid e₀ e₁ ep lt le q₁ q₂ T₁ T₂ t nq₁ nq₂ tp₁ tp₂ ht
  have a := one R d rp (le_min_iff.mp rad).1 dp (le_min_iff.mp wid).1
    e₀ e₁ ep lt le q₁ T₁ t nq₁ tp₁ ht
  have b := two R d rp (le_min_iff.mp rad).2 dp (le_min_iff.mp wid).2
    e₀ e₁ ep lt le q₂ T₂ t nq₂ tp₂ ht
  filter_upwards [eventually_gt_atTop (0:ℝ),a,b] with L hl i j
  exact ⟨hl,amplitude_vacuum hh L,amplitude_speed p hl,i,j⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData

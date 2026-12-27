/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferTime

/-! # The same averaging scales for both one-point and two-point dissipation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open Change.Harmonic Translate
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {α η h R ε a b : ℝ} {W : ℝ → Y × Y → ℝ} {χ : Y → ℝ} {u v : ℝ → ℝ}

variable {rate : Fin 6 → ℝ} {path : ScalePath} {C : ℝ}

/-- All admissible two-point weights can be chosen after the scale.
The cutoff is shared with the one-point estimate. -/
def SecondWithin (C : ℝ) (χ : Y → ℝ) (v : ℝ → ℝ) (rate : Fin 6 → ℝ)
    (path : ScalePath) : Prop :=
  ∀ᶠ n in atTop, ∀ (i : Fin 6) (η : ℝ), η ∈ Ioc (0:ℝ) 1 →
    ∀ W : ℝ → Y × Y → ℝ, Measurable (Function.uncurry W) →
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), SecondWeight η χ v (W t)) →
      let J := secondCost r i (rate i) (path.a n*path.δ n) (path.δ n) W
      Integrable (Function.uncurry J) ((volume.restrict (Ioc 0 T)).prod volume) ∧
      IntegrableOn (fun t => ∫ x, J t x) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, ∫ x, J t x) ≤ C

theorem second_within (c : Annulus h R χ) (d₀ : Change.Harmonic.Profile u)
    (j : RadialMove v u) (p : ∀ i, 0 ≤ rate i) (l : within r C χ u rate path) :
    SecondWithin r (transferFactor*C) χ v rate path := by
  filter_upwards [l] with n y i η a W m w
  have s := path.positive n
  obtain ⟨z,k,f⟩ := primed_time r c d₀ j i (mul_pos (path.window n).1 s) s
    a.1 a.2 (p i) m w
  exact ⟨z,k,f.trans (mul_le_mul_of_nonneg_left (y i) transferFactor_pos.le)⟩

/-- The enlarged constant still does not depend on either smoothing
width, on the radial separation from zero or on the normal interval. -/
theorem uniform_second (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3) (size : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ Z₀ d₀ : ℝ, 0 < d₀ →
      ∃ (h : ℝ) (χ : Y → ℝ) (path : ScalePath),
        Annulus h (2*R) χ ∧ (∀ x, χ x ≤ 1) ∧
        (∀ x : Y, |x.1| ≤ Z₀ → d₀ ≤ ‖x.2‖ → ‖x.2‖ ≤ R → χ x = 1) ∧
        (∀ n, 2*path.δ n ≤ h) ∧ Regular r rate (tsupport χ) path ∧
        within r (C * (1 + log (1/ε))) χ (singular ε) rate path ∧
        within r (C * (1 + log (1/ε))) χ (fun z => z⁻¹) rate path ∧
        SecondWithin r (transferFactor * (C * (1 + log (1/ε)))) χ (w ε) rate path ∧
        SecondWithin r (transferFactor * (C * (1 + log (1/ε)))) χ (fun _ => 1) rate path := by
  obtain ⟨C,k,g⟩ := uniform r rate p law size
  refine ⟨C,k,?_⟩
  intro ε pe le Z₀ d₀ pd
  obtain ⟨h,χ,b,m,a,l,v,z,f,q⟩ := g ε pe le Z₀ d₀ pd
  exact ⟨h,χ,b,m,a,l,v,z,f,q,
    second_within r m (inverse_profile ε) (singular_move ε) p f,
    second_within r m floor_profile floor_move p q⟩

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

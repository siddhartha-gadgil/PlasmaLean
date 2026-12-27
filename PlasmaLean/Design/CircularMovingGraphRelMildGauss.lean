/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildEvolution
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeakGauss

/-! # The Maxwell constraints for a bounded kinetic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field)

open Average

variable {M N ρ : ℝ} {K : ℝ≥0} {F : ℝ → Total → Total} {x₀ : Total}
  {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

def Conserves (q : Fin 6 → ℝ) (T ρ M N : ℝ) (F : ℝ → Total → Total) :=
  ∀ t ∈ Icc 0 T, ∀ x, Box (M+t*N) x →
    ∀ᵐ y, Species.density q (F t x) y = ρ * Species.density q x y

variable {m q pm k p D} (e : Evolution m q pm k p D ρ M N F x₀ u₀ u f)
include e

theorem Evolution.identical {s : ℝ} (h : s ∈ Icc 0 T) :
    extendGain p M N F s (f s) = F s (f s) := by
  rw [extend_eq p h,(e.box s h).fix]

theorem Evolution.extended :
    Solves (flights m q pm k p D 1 u) ρ (extendGain p M N F) x₀ T f := by
  refine ⟨e.equation.cont,?_⟩
  intro t ht
  rw [e.equation.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [e.identical (uIcc_subset_Icc ⟨le_rfl,p⟩ ht hs)]

theorem Evolution.gauss (b : Safe F K T ρ M N)
    (zero : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence u₀ φ ψ = 0)
    (neutral : ∀ᵐ y, Species.density q x₀ y = 0)
    (l : Conserves q T ρ M N F)
    (t : Window T) (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ))
    (i : HasCompactSupport (⇑ψ)) :
    divergence (u t) φ ψ = Species.charge q (f t.val) (k.mollify φ h) := by
  refine Species.gauss m q pm (E k p u) (B k p D u) k p u₀
    (emission m q pm T e.equation.cont) u e.field.equation ?_
    (b.extend p) e.extended ?_ (fun _ => rfl) t φ ψ h i
  · intro φ ψ h i
    rw [zero φ ψ i,charge_density]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [neutral] with y hy
    rw [hy,zero_smul,Pi.zero_apply]
  intro s hs
  rw [e.identical hs]
  exact l s hs _ (e.box s hs)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

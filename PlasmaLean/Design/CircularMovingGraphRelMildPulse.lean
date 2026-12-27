/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildSource

/-! # A smoothed pulse with a local source and the actual angular jumps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    (a : Source q T ρ M N P G)
    {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

structure Pulse (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (D : Field) (δ R : ℝ)
    (x₀ : Total) (u₀ : MaxwellGroup.State) (u : History T) (f : ℝ → Total) : Prop where
  evolution : Evolution m q pm k p D (ρ+δ⁻¹) M N (a.gain h δ) x₀ u₀ u f
  fuel : ∀ t ∈ Icc 0 T, Capped fuels M (f t)
  location : ∀ t ∈ Icc 0 T,
    (∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+t) → f t z = 0) ∧
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0
      (P + ∫ s in (0:ℝ)..t, ‖q‖ * ‖observedE k p u s‖) → f t z = 0
  constraints : ∀ (t : Window T) (φ ψ : ScalarTest) (b : HasCompactSupport (⇑φ)),
    HasCompactSupport (⇑ψ) →
    MaxwellGroup.divergence (u t) φ ψ = Species.charge q (f t.val) (k.mollify φ b)

variable (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (D : Field)
    {x₀ : Total} {u₀ : MaxwellGroup.State}

theorem Source.pulse (d : 0 < δ) (j : Start q M P R x₀) (r : RealState u₀)
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) :
    ∃ u f, Pulse a h m pm k p D δ R x₀ u₀ u f := by
  have v := a.bounded h d
  obtain ⟨u,f,e,b⟩ := v.coupled m q pm k p D (a.local_gain h δ)
    (a.momentum h δ) j.spatial j.momentum j.box r
  have c : Capped fuels M x₀ := Eventually.mono j.box (fun _ hy _ => hy)
  exact ⟨u,f,e,e.fuel v (a.capped h d) a.safe.start.le c,b,
    e.gauss v z j.neutral (a.conserved h δ)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

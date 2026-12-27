/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierFront

/-! # The integrated slot estimate on the realized column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

variable {ε B F H₀ : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J : ℝ → Y × Y → ℝ}

variable {W : ℝ → Y × Y → ℝ} {S : Set Y} {N R I D₀ : ℝ}

/-- The two-point inequality before bounding the physical reaction increments.
The constants precede all choices of separation, radial weight and terminal window. -/
theorem slot (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (i : Fin 6) (cl : ContDiff ℝ 1 (fun q => l.val (i,q)))
    (cr : ContDiff ℝ 1 (fun q => r₀.val (i,q)))
    (front : ∀ R : ℝ, FrontPair.Uniform T
      (fun η ρ => FrontPair.joint R η ρ (speciesPhase r i))) :
    SlotEstimate r Q i (rate i) := by
  let P₀ := max 1 (L+1)
  have e : 1 ≤ P₀ := le_max_left _ _
  have b := one_pos.trans_le e
  have wide : L+1 ≤ P₀ := le_max_right _ _
  obtain ⟨A,C,I,H₀,a,c,u,f⟩ := issued r src rate p law b i cl cr
  obtain ⟨N,n,g⟩ := uniform_point r (H₀:=H₀) (Q:=Q) i (law i) b (zero_le_one.trans c)
  obtain ⟨B,m,y⟩ := ordinary_bound r i (by positivity : 0 < 2*P₀+1)
  obtain ⟨δ,S,d₀,s,v⟩ := front_bounds (front (2*P₀+1))
  obtain ⟨D₀,d₁,j⟩ := Rim.spacetime r i (rate i) e wide
  let R := Rim.price P₀ * (r.C+r.C)
  have r₀ : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  have o : 0 ≤ R := mul_nonneg (Rim.price_pos _) (add_nonneg r₀ r₀)
  refine ⟨δ,_,d₀,price_pos r.pt.le n m o u s d₁ H₀,?_⟩
  intro η ε h q l k d v₀ key ψ t y₀
  have w : Variation.Weight ε v₀ := key.kind
  have pe := h.trans_le q
  obtain ⟨Z₀,lz,_,terminal⟩ := Rim.terminal r e wide pe l h k
  have z : 0 < Z₀ := lt_of_lt_of_le (by positivity) lz
  obtain ⟨J,j₀,_,j₁,rc⟩ := j ε η v₀ pe l h k w Z₀ lz
  obtain ⟨sg,sg'⟩ := v h q l d w
  obtain ⟨G,gd,launch⟩ := f η ε h q l v₀ key
  obtain ⟨_,test,_⟩ := admits gd.toFactor t h z b a
  have point₀ := g h (q.trans l) w z gd t y₀ rc
  have bound := integrate r src test h q l w t y₀ n m o sg j₀
    (terminal v₀ w i) (y η ε h q l v₀ w) point₀
  obtain ⟨x₁,x₂,x₃⟩ := pair_sum r src i t h q l w
  rw [x₃]
  exact cover r.pt.le n m o u s d₁
    (le_add_of_nonneg_right (log_nonneg ((one_le_div pe).mpr l))) x₁ x₂
    (launch ψ t Z₀ z) bound sg' j₁

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetResidual

/-! # Simultaneous three-dimensional approximants for any compact momentum annulus -/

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

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

open WeakSpin Translate Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def population (i : Fin 6) := c.lift (speciesPhase r i)

def spatial (b : ScalePath) (n : ℕ) (i : Fin 6) :=
  c.lift (averaged r i (b.a n*b.δ n) (b.δ n))

def comparisonProfile (b : ScalePath) (ks : ℕ → ℝ) (n : ℕ) (i : Fin 6) :=
  c.lift (Causal.profile r i (b.a n*b.δ n) (b.δ n) (ks n))

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {K : Set Point} {η R : ℝ}

/-- Smooth on all of spacetime, with convergence on the specified window.
The derivative cost is compared to the spatial mollification on the very
same sequence so the uniform variation estimate applies directly. -/
structure Approximation (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (K : Set Point)
    (rate : Fin 6 → ℝ) (b : ScalePath) (ks : ℕ → ℝ) : Prop where
  smooth : ∀ n i, ContDiff ℝ ∞ (c.comparisonProfile r b ks n i)
  initial : ∀ i, SmallL1 (volume.restrict K) (fun n y =>
    c.comparisonProfile r b ks n i (0,y) - seedProfile l r₀ Z i (c.reduced y))
  density : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K) (fun n z =>
    c.comparisonProfile r b ks n i z - c.population r i z)
  residual : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K) (fun n z =>
    c.kinetic r i (rate i) (c.comparisonProfile r b ks n i) z - c.emission Q i z)
  gradient : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K) (fun n z =>
    ‖grad (c.comparisonProfile r b ks n i) z -
      fderiv ℝ (sliceP (c.spatial r b n i) z) z.2.2‖)

theorem approximation (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact K) (pe : 0 < η) (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R) :
    ∃ (b : ScalePath) (ks : ℕ → ℝ), (∀ n, b.δ n < η) ∧ (∀ n, 0 < ks n) ∧
      (∀ n, ks n ≤ b.δ n ^ 2) ∧ Tendsto ks atTop (𝓝 0) ∧
        c.Approximation r Q K rate b ks := by
  obtain ⟨b,y,h,k₁,k₂,v,m⟩ := Causal.gradient_approximation r src rate p law
    (c.base_compact k) pe (c.annulus s)
  have pa n := mul_pos (b.window n).1 (b.positive n)
  have u (i n) := Causal.profile_smooth r i (pa n) (b.positive n) (k₁ n)
  refine ⟨b,y,h,k₁,k₂,v,fun n i => c.smooth (u i n),
    fun i => c.initial k (m i T le_rfl).2.2.2,fun i A j => c.spacetime k (m i A j).1,?_,?_⟩
  · intro i A j
    apply (c.spacetime k (m i A j).2.1).congr
    exact fun n => ae_of_all _ fun z => (c.error r Q i (rate i) (pa n)
      (b.positive n) (k₁ n) z).symm
  intro i A j
  apply (c.spacetime k (m i A j).2.2.1).congr
  intro n
  apply ae_of_all
  intro z
  exact (c.gradient_difference (u i n) z
    (V:=averaged r i (b.a n*b.δ n) (b.δ n))
    (sweep_smooth (species_local r i _) (rectangle_smooth _ _)
      (rectangle_compact (pa n) (b.positive n)))).symm

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

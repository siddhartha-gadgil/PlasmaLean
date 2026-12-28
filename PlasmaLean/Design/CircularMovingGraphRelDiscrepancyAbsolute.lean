/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySecond

/-! # Absolute comparison with matched two-zone or plasma-vacuum launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

open Translate
variable {ρ Y : ℝ} {α : Fin 6 → ℝ} {b : ScalePath} {X : ℕ → Weight}

open GraphMetric.PlanarCap

def Matched (A : ℝ) (D : Set Space) (R : ℝ) (F₀ : ℕ → Profile) :=
  ∀ {φ : Weight} {ρ : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {α : Fin 6 → ℝ} {b : ScalePath} {X : ℕ → Weight},
    RingTest A D ρ R φ → c.CompactLaw r Q (D ×ˢ band ρ R) α b X →
    ∃ j : ℕ → ℝ, Tendsto j atTop (𝓝 0) ∧
      ∀ k, Tendsto (fun n => launch φ (X k) (F₀ n)) atTop (𝓝 (j k))

theorem matched_particles {p : Preparation} {κ : ℝ} (x : Zone p κ 1) (y : Zone p κ 0.9)
    {I O : Set Space} {w : ℕ → Total} {center : ℕ → Space} {M₀ : ℝ}
    (i : MeasurableSet I) (o : MeasurableSet O)
    (m : ∀ K : Set Space, ∀ᵐ u : Space, u ∈ D → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 I O (u,i,v) = seedProfile l r₀ Z i (c.reduced (u,v)))
    (at0 : ∀ n, At (center n) (w n) (F₀ n))
    (box : ∀ n, Box M₀ (w n))
    (lim : ∀ a ρ, Tendsto (fun n => ∫ u in ball a ρ ×ˢ univ,
      ‖w n (GraphMetric.PlanarCap.shifted (center n) u) - particles x y 1 I O u‖^2 ∂Species.ν)
        atTop (𝓝 0)) :
    Matched c r A D R F₀ := by
  intro φ ρ Q α b X h law
  exact launch_iterated c r x y law h.probe.toProbe h.supp i o (m _) at0 box lim

/-- An absolute comparison law for arbitrary positive annular probes.
The only remaining smoothing occurs in the momentum-gradient term.
Each scale can be made small *after* the spatial and momentum supports,
the probe, and the reaction weights have been fixed. -/
def Absolute (A : ℝ) (D : Set Space) (R K : ℝ)
    (U : Spacetime → Values) (M : Fin 6 → XP → ℝ) :=
  ∀ {φ : Weight} {ε : ℝ} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ},
    Envelope A D R ε φ ψ W → ∃ b : ScalePath,
    ∀ tol : ℝ, 0 < tol → ∀ᶠ k in atTop,
      (∀ i, Integrable (spatialPrice c r φ U b k i) (zone A D R)) ∧
      0 ≤ form (zone A D L) (adjointLimit masses (charges e) angle U φ) M +
        (K * form (zone A D L) (probe ψ W) M + spatialCost c r (zone A D R) φ U b k) + tol

variable (p : Prefix c r S A C R D τ f a s F z ι g Q K δ V U F₀ M)
include p

theorem Prefix.absolute (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (u : Measurable U) (bd : ∀ᵐ x ∂volume.restrict (sectionSet A D), ‖U x‖ ≤ Y)
    (m : Matched c r A D R F₀) :
    Absolute c r A D R K U M := by
  intro φ ε ψ W env
  obtain ⟨ρ,w⟩ := env.localTest.ring
  have k := w.probe.closed.prod (band_compact ρ R)
  have h : ∀ x ∈ D ×ˢ band ρ R, ‖x.2‖ ∈ Icc (2*(ρ/2)) R := by
    intro x hx
    rw [show 2*(ρ/2) = ρ by ring]
    exact hx.2
  obtain ⟨b,_,_,_,_,_,ap⟩ := c.approximation r p.source α pos law k
    (half_pos w.positive) h
  obtain ⟨X,l⟩ := c.localize r k ap
  obtain ⟨j,v,y⟩ := m w l
  exact ⟨b,fun _ t => p.second c r law w env l u bd v y t⟩

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

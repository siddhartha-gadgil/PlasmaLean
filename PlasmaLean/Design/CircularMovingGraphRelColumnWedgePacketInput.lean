/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketStream

/-! # Physical comparison costs on a compact phase tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

def gap (f : Cone.Box) (y : ℝ × Space) := f.val y.1 (y.2 2) (lateral y.2)

def kick (e : ℝ) (f : Cone.Box) (m : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain) :=
  |charges e i| * gap f (Remove.location z) * m i z

/-- The external reaction estimate is charged against the entire discrepancy
on the fixed momentum cap. -/
def reaction (T : ℝ) (K : Set Space) (V : Fin 6 → ℝ → ℝ) (m : Fin 6 → Domain → ℝ)
    (ψ : ℝ × Space → ℝ) :=
  ∑ i, ∫ z, ψ (Remove.location z) * V i ‖z.2.2‖ * m i z ∂region T K

def gradientSlot (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (V : Fin 6 → ℝ → ℝ) (B a h : ℝ) (ψ : ℝ × Space → ℝ)
    (i : Fin 6) (z : Domain) :=
  if ‖z.2.2‖ ≤ 2*B then
    ψ (Remove.location z) * V i ‖z.2.2‖ * |charges e i| * gap f (Remove.location z) *
      ‖Variation.productGrad (a*h) h (speciesPhase r i z.1) (z.2.1 2,z.2.2)‖
  else 0

def gradient (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (K : Set Space) (V : Fin 6 → ℝ → ℝ) (B a h : ℝ) (ψ : ℝ × Space → ℝ) :=
  ∑ i, ∫ z, gradientSlot r f V B a h ψ i z ∂region T K

def adjoint (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (K : Set Space) (m : Fin 6 → Domain → ℝ) (φ : Pulse.Weight) :=
  Remove.total T K (planar r) (fun i => diffusive (angle i)) m 0 (kick e f m) φ

/-- The smoothing scales may depend on the annulus and the tolerance.
The aspect ratio a is distinct from the normal radius a*h. -/
def Estimate (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (K : Set Space) (m : Fin 6 → Domain → ℝ) (V : Fin 6 → ℝ → ℝ)
    (B A J : ℝ) (ψ : ℝ × Space → ℝ) (φ : Pulse.Weight) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ h ∈ Ioc 0 ε,
      0 ≤ adjoint r f K m φ + J * (A * reaction T K V m ψ + gradient r f K V B a h ψ) + δ

def BaseInput (r : Realization T e M P D Z L d par angle H l r₀)
    (f : Cone.Box) (m : Fin 6 → Domain → ℝ) (B A : ℝ) : Prop :=
  ∀ ρ χ, Cone.NormalTest T ρ → Cone.TangentTest χ →
    ∀ θ ξ, TimeTest T θ ξ →
      ∃ K : Set Space, IsCompact K ∧ tsupport (spatial ρ χ) ⊆ K ∧
        ∀ᶠ b in 𝓝[>] 0, Remove.Annular (ψ := tube θ ρ χ) B b
          (baseTests B b (tube θ ρ χ)) →
        Estimate r f K m (fun _ _ => 1) B A 1 (tube θ ρ χ)
          (baseTests B b (tube θ ρ χ))

def MixedInput (v : Family r α R) (f : Cone.Box) (m : Fin 6 → Domain → ℝ)
    (B A : ℝ) : Prop :=
  ∀ n ρ χ, Cone.NormalTest T ρ → Cone.TangentTest χ →
    ∀ θ ξ, TimeTest T θ ξ → ∀ᶠ γ in 𝓝[>] 0, γ ≤ Cone.cutoff n →
      ∃ K : Set Space, IsCompact K ∧ tsupport (spatial ρ χ) ⊆ K ∧
        ∀ᶠ b in 𝓝[>] 0, Remove.Annular (ψ := tube θ ρ χ) B b
          (v.tests n B γ b (tube θ ρ χ)) →
        Estimate r f K m (Multiplier.collisionWeights α n) B A (5/4) (tube θ ρ χ)
          (v.tests n B γ b (tube θ ρ χ))

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

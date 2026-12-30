/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLater

/-! # Inputs to the retarded field estimate without an upper rate cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail Real

variable {m : Fin 6 → ℝ}

def Whole (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (b : Symbol) (c : Profile)
    (L : ℝ) (C H S ρ : ℝ) : Prop :=
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, 0 ≤ α i),
      ∃ δ₀ > (0:ℝ), ∀
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, δ ≤ δ₀ → Caps r C H L S →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T,
        |1/(4*π) * ∫ s in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) s (f s) ∂sphereLaw| ≤
        A + A * ∫ s in (0:ℝ)..t, size k p u H s

def SplitLaw (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (b : Symbol) (c : Profile)
    (A : ℝ) (C H S ρ : ℝ) : Prop :=
    ∃ X ≥ 0, ∀ L ≥ A, ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ η > 0, ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, 0 ≤ α i),
      ∃ δ₀ > (0:ℝ), ∀
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, δ ≤ δ₀ → Budget r C H A L S J →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, scan A f K s ≤ η) →
        |1/(4*π) * ∫ s in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) s (f s) ∂sphereLaw| ≤
        X + X * ∫ s in (0:ℝ)..t, size k p u H s

/-- Two field estimates. The regularization threshold can depend on
the rates. The momentum radius and the small-tail tolerance cannot. -/
def Supplies : Prop :=
  ∀ {m : Fin 6 → ℝ} (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    {b : Symbol} {c : Profile}, Smooth b → (∀ i, Continuous (c i)) →
    Admits m b → ∀ C H S ρ : ℝ,
    (∀ L, Whole pm q b c L C H S ρ) ∧ (∀ A, 1 ≤ A → SplitLaw pm q b c A C H S ρ)


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

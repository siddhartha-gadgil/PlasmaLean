/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakWorkPath

/-! # Timelike electric-field work from bulk control of translated pulses -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


/-- No radius, reference profile or acceleration condition enters the
work estimate. A single good translation is sufficient on each path. -/
def Nearby (_r : Pulse a h m pm k p D δ R x₀ u₀ u f) (A X τ : ℝ) (v : ℝ≥0) (η B₀ : ℝ) :=
  ∀ γ : ℝ → Space, LipschitzWith v γ →
    ∃ y : Space, ∃ F : Space × ℝ → ℝ, Cover _r A X y F τ ∧ bulk F (γ 0) τ ≤ η ∧
      PathCap.cost (E k p u) τ (fun t => γ t+y) ≤ B₀

/-- Only the bulk tolerance is allowed to depend on the large stopping
cutoff, winding size, source Lipschitz constant or subluminal speed.
The first price depends on the lower comparison cutoff A. -/
theorem path_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (pa : 1 ≤ A) (sg : Sample.Singular A rate)
    (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J X τ : ℝ),
      0 ≤ τ → ∀ v : ℝ≥0, v < 1 →
      ∃ η > 0, ∀ {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε V B₀ : ℝ}, k.UnitAt ε → ε ≤ 1 → τ ≤ T → FreeBound k u₀ T V →
          Nearby r A X τ v η B₀ →
          PathCap.Budget v (E k p u) τ (B₀ + τ * (V+V+Z) + 1) := by
  obtain ⟨Z,pz,g⟩ := response_price pm q h pa sg C S ρ
  refine ⟨Z,pz,?_⟩
  intro L la sl G J X τ pt v slow
  obtain ⟨W,pw,b⟩ := g L la sl G J
  obtain ⟨η,pe,l⟩ := spread_small slow pt X W pw
  refine ⟨η,pe,?_⟩
  intro T M N P R δ d a k p D x₀ u₀ u f r cap div ε V B₀ unit small le free near γ path
  obtain ⟨y,F,c,h,e⟩ := near γ path
  obtain ⟨i,j⟩ := l unit small c.law path h
  refine (compare_cost (Z:=Z) free le pt p u γ path.continuous y i j ?_).trans
    (add_le_add (add_le_add e le_rfl) le_rfl)
  intro t ht
  exact (b cap div unit t _ y (c.prefix ht)).1

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

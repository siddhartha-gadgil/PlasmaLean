/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniformResponse

/-! # Uniform timelike work before all angular laws -/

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


open RelJump

theorem uniform_path (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J X τ : ℝ),
      0 ≤ τ → ∀ v : ℝ≥0, v < 1 →
      ∃ η > 0, ∀ {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε V B₀ : ℝ}, k.UnitAt ε → ε ≤ 1 → τ ≤ T → FreeBound k u₀ T V →
          Nearby r A X τ v η B₀ →
          PathCap.Budget v (E k p u) τ (B₀ + τ * (V+V+Z) + 1) := by
  obtain ⟨Z,pz,g⟩ := uniform_response pm q (A:=A) C S ρ
  refine ⟨Z,pz,?_⟩
  intro rate h L sl G J X τ pt v slow
  obtain ⟨W,pw,b⟩ := g h L sl G J
  obtain ⟨η,pe,l⟩ := spread_small slow pt X W pw
  refine ⟨η,pe,?_⟩
  intro T M N P R δ d a k p D x₀ u₀ u f r cap div ε V B₀ unit small le free near γ path
  obtain ⟨y,F,c,h,e⟩ := near γ path
  obtain ⟨i,j⟩ := l unit small c.law path h
  refine (compare_cost (Z:=Z) free le pt p u γ path.continuous y i j ?_).trans
    (add_le_add (add_le_add e le_rfl) le_rfl)
  intro t ht
  exact (b cap div unit t _ y (c.prefix ht)).1

theorem uniform_resolved (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (C S ρ : ℝ) (ps : 0 < S) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate →
    ∀ {G : ℝ → Cell → Cell} {J d β V : ℝ} {v : ℝ≥0},
      0 ≤ β → 0 ≤ V → v < 1 →
    ∀ {T M N P R δ ε : ℕ → ℝ}
      {a : ∀ n, Source q (T n) ρ (M n) (N n) (P n) G}
      {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
      {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
      {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}
      {r : ∀ n, Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n)},
      (∀ᶠ n in atTop, Tail.Budget (r n) C d A L S J) →
      (∀ n, ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) →
        MaxwellGroup.divergence (u₀ n) φ ψ = 0) →
      (∀ n, (k n).UnitAt (ε n)) → (∀ n, ε n ≤ 1) →
      (∀ᶠ n in atTop, FreeBound (k n) (u₀ n) (T n) V) →
      (∀ τ ∈ Ioo 0 S, ∀ᶠ n in atTop, τ ≤ T n) →
      (∀ τ ∈ Ioo 0 S, Resolved (fun n => E (k n) (p n) (u n))
        (fun n => B (k n) (p n) (D n) (u n)) f τ A β) →
      ∀ᶠ n in atTop, PathCap.Budget v (E (k n) (p n) (u n)) (T n) (finalWork S β V Z) := by
  obtain ⟨Z,pz,price⟩ := uniform_path pm q (A:=A) C S ρ
  refine ⟨Z,pz,?_⟩
  intro rate h L sl G J d β V v pb pv slow T M N P R δ ε a k p D x₀ u₀ u f r paid div unit thin free
    reach resolved
  obtain ⟨τ,short,margin⟩ := terminal_time ps J
  obtain ⟨η,pe,bound⟩ := price h L sl G J (padding L C J) τ short.1.le v slow
  have comp := (resolved _ short).nearby paid short.1.le (reach _ short) slow pe
  filter_upwards [comp,paid,free,reach _ short] with n c j i l
  exact terminal j short.1.le l margin pv pb pz
    (bound j (div n) (unit n) (thin n) l i c)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

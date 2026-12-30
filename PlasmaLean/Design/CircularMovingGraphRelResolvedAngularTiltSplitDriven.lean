/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTailDriven
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSupplies
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltAdmissible

/-! # Uniform field estimates with no upper angular rate cutoff -/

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

namespace Tail


variable {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {A : ℝ}

theorem driven_all (supply : Tilt.Supplies) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (pa : 1 ≤ A) (C H S ρ : ℝ) (e : Space) :
    ∃ X ≥ 0, ∀ L ≥ A, ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ η > 0, ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, 0 ≤ α i),
      ∃ δ₀ > (0:ℝ), ∀
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, δ ≤ δ₀ → Budget r C H A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε → ∀ t : MaxwellGroup.Window T, ∀ x : Space,
        (∀ s ∈ Icc 0 t.val, scan A f (doubled k x) s ≤ η) →
        let Z := k.observe (u t - MaxwellGroup.free t.val u₀) x
        let B := X + X * ∫ s in (0:ℝ)..t.val, size k p u H s
        |⟪readE Z,e⟫| ≤ B ∧ |⟪readB Z,e⟫| ≤ B := by
  obtain ⟨X,px,v⟩ := (supply pm q (electric_smooth pm q e) (charge_cont pm q e)
    (Tilt.electric_admits pm q e) C H S ρ).2 A pa
  obtain ⟨Y,py,w⟩ := (supply pm q (c := 0) (magnetic_smooth pm q e)
    (fun _ => continuous_const) (Tilt.magnetic_admits pm q e) C H S ρ).2 A pa
  refine ⟨max X Y,px.trans (le_max_left _ _),?_⟩
  intro L la G J
  obtain ⟨α,hα,v₁⟩ := v L la G J
  obtain ⟨β,hβ,w₁⟩ := w L la G J
  refine ⟨min α β,lt_min hα hβ,?_⟩
  intro α₀ ha
  obtain ⟨x₁,b,v₀⟩ := v₁ ha
  obtain ⟨y,c,w₀⟩ := w₁ ha
  refine ⟨min x₁ y,lt_min b c,?_⟩
  intro rate law h T M N P R δ a k p D x₀ u₀ u f r fine cap z ε unit t x sm
  obtain ⟨ck,hk,nk⟩ := doubled_ok k unit x
  obtain ⟨d,j⟩ := r.driven_moments z t x e
  have l := size_integral k p u H t.property.1
  dsimp only
  rw [d,j]
  constructor
  · exact (v₀ law h (le_min_iff.mp fine).1 cap ck hk nk.le _ t.property (fun s hs => (le_min_iff.mp (sm s hs)).1)).trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) l))
  · exact (w₀ law h (le_min_iff.mp fine).2 cap ck hk nk.le _ t.property (fun s hs => (le_min_iff.mp (sm s hs)).2)).trans (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) l))

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

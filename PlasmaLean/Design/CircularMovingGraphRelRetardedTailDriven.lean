/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailTime

/-! # The observed electric and magnetic fields at an admissible tail size -/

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

theorem driven_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (pa : 1 ≤ A)
    (sg : Sample.Singular A rate) (C H S ρ : ℝ) (e : Space) :
    ∃ X ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ η > 0, ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Budget r C H A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε → ∀ t : MaxwellGroup.Window T, ∀ x : Space,
        scan A f (doubled k x) t.val ≤ η →
        let Z := k.observe (u t - MaxwellGroup.free t.val u₀) x
        let B := X + X * ∫ s in (0:ℝ)..t.val, size k p u H s
        |⟪readE Z,e⟫| ≤ B ∧ |⟪readB Z,e⟫| ≤ B := by
  obtain ⟨X,px,v⟩ := cone_uniform pm q (electric_smooth pm q e) (charge_cont pm q e)
    h pa sg C H S ρ
  obtain ⟨Y,py,w⟩ := cone_uniform (c := 0) pm q (magnetic_smooth pm q e)
    (fun _ => continuous_const) h pa sg C H S ρ
  refine ⟨max X Y,px.trans (le_max_left _ _),?_⟩
  intro L la sl G J
  obtain ⟨α,hα,v₁⟩ := v L la sl G J
  obtain ⟨β,hβ,w₁⟩ := w L la sl G J
  refine ⟨min α β,lt_min hα hβ,?_⟩
  intro T M N P R δ a k p D x₀ u₀ u f r cap z ε unit t x sm
  obtain ⟨ck,hk,nk⟩ := doubled_ok k unit x
  obtain ⟨d,j⟩ := r.driven_moments z t x e
  have l := size_integral k p u H t.property.1
  dsimp only
  rw [d,j]
  constructor
  · exact (v₁ cap ck hk nk.le _ t.property (le_min_iff.mp sm).1).trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) l))
  · exact (w₁ cap ck hk nk.le _ t.property (le_min_iff.mp sm).2).trans (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) l))

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

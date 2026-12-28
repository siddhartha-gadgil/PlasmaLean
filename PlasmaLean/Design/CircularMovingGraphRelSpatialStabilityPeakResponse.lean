/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSpread
public import PlasmaLean.Design.CircularMovingGraphRelRetardedGronwallBase

/-! # Subtracting smoothed Maxwell responses at translated sensors -/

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


theorem spread_nonneg (a : Control F X) (K : Space → ℝ) (pt : 0 ≤ t) :
    0 ≤ spread K F t :=
  integral_nonneg fun _ => intervalIntegral.integral_nonneg pt fun _ _ => a.positive _ _ _

def driven (k : MaxwellGroup.Kernel) {T : ℝ} (u : History T) (u₀ : MaxwellGroup.State)
    (t : MaxwellGroup.Window T) (x : Space) :=
  k.observe (u t - MaxwellGroup.free t.val u₀) x

theorem scalar_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (pa : 1 ≤ A) (sg : Sample.Singular A rate)
    (C S ρ : ℝ) (e : Space) :
    ∃ Z ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε → ∀ (t : MaxwellGroup.Window T) (x y : Space),
          Cover r A X y F t.val →
          let V := driven k u u₀ t (x+y) - driven k u u₀ t x
          let D := Z + W * spread (doubled k x) F t.val
          |⟪readE V,e⟫| ≤ D ∧ |⟪readB V,e⟫| ≤ D := by
  obtain ⟨Y,py,j⟩ := cone_price pm q (electric_smooth pm q e) (charge_cont pm q e) h pa sg C S ρ
  obtain ⟨B₀,_,z⟩ := cone_price (c:=0) pm q (magnetic_smooth pm q e)
    (fun _ => continuous_const) h pa sg C S ρ
  refine ⟨max Y B₀,py.trans (le_max_left ..),?_⟩
  intro L la sl G J
  obtain ⟨W,pw,bnd⟩ := j L la sl G J
  obtain ⟨U,_,v⟩ := z L la sl G J
  refine ⟨max W U,pw.trans (le_max_left ..),?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap div ε unit t x y a₀
  have u := doubled_test unit x
  have w := doubled_test unit (x+y)
  have g := spread_nonneg a₀.law (doubled k x) t.property.1
  obtain ⟨e₀,b₁⟩ := r.driven_moments div t x e
  obtain ⟨e₁,b₂⟩ := r.driven_moments div t (x+y) e
  simp only [map_sub,inner_sub_left,driven,e₁,e₀,b₂,b₁]
  constructor
  · exact (bnd cap u w (doubled_displace k x y) _ t.property a₀).trans
      (add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_left ..) g))
  exact (v cap u w (doubled_displace k x y) _ t.property a₀).trans
    (add_le_add (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) g))

theorem response_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (pa : 1 ≤ A) (sg : Sample.Singular A rate)
    (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε → ∀ (t : MaxwellGroup.Window T) (x y : Space),
          Cover r A X y F t.val →
          let V := driven k u u₀ t (x+y) - driven k u u₀ t x
          let D := Z + W * spread (doubled k x) F t.val
          ‖readE V‖ ≤ D ∧ ‖readB V‖ ≤ D := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  choose Y _ j using fun i => scalar_price pm q h pa sg C S ρ (e i)
  refine ⟨3*‖Y‖,by positivity,?_⟩
  intro L la sl G J
  choose W _ bnd using fun i => j i L la sl G J
  refine ⟨3*‖W‖,by positivity,?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap div ε unit t x y a₀
  have g := spread_nonneg a₀.law (doubled k x) t.property.1
  have l (i) := bnd i cap div unit t x y a₀
  have a (i) : Y i + W i * spread (doubled k x) F t.val ≤
      ‖Y‖ + ‖W‖ * spread (doubled k x) F t.val :=
    add_le_add ((le_abs_self _).trans (norm_le_pi_norm Y i))
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm W i)) g)
  dsimp only
  rw [mul_assoc,← mul_add]
  exact ⟨summed_components (by positivity) (fun i => (l i).1.trans (a i)),
    summed_components (by positivity) (fun i => (l i).2.trans (a i))⟩

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

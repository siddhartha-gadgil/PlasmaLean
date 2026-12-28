/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTangent

/-! # Price of subtracting two retarded cone readings -/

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


theorem cone_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (h : ∀ i, Measurable (rate i))
    (pa : 1 ≤ A) (sg : Sample.Singular A rate) (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K K' : Space → ℝ} {y : Space}, TestKernel K → TestKernel K' →
        (∀ z, K' (z+y) = K z) → ∀ t ∈ Icc 0 T, Cover r A X y F t →
        |1 / (4 * Real.pi) * lightCone K' t c b f -
          1 / (4 * Real.pi) * lightCone K t c b f| ≤ Z + W * spread K F t := by
  obtain ⟨Y,py,j⟩ := normal_price pm q e cc h pa sg C S ρ
  obtain ⟨B₀,p₀,z⟩ := tangent_price pm q e h C A S
  refine ⟨|1/(4*Real.pi)| * (Y+(B₀+B₀)),by positivity,?_⟩
  intro L la sl G J
  obtain ⟨W,pw,bnd⟩ := j L la sl G J
  obtain ⟨U,pu,v⟩ := z L
  refine ⟨|1/(4*Real.pi)| * (W+(U+U)),by positivity,?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap K K' y d₁ d₂ eq t ht a₀
  have i := Cover.scans d₁ d₂ eq ht a₀
  have a₁ := (v cap d₁ t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left i.1 pu) _)
  have a₂ := (v cap d₂ t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left i.2 pu) _)
  have a₃ := bnd cap d₁ d₂ eq t ht a₀
  have a₄ := (abs_sub _ _).trans (add_le_add a₂ a₁)
  have eq' : lightCone K' t c b f - lightCone K t c b f =
      normalPart K' t m c b f - normalPart K t m c b f +
      (lightCone K' t 0 (tangential m b) f - lightCone K t 0 (tangential m b) f) := by
    unfold normalPart
    ring
  rw [← mul_sub,abs_mul,eq']
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a₃ a₄))
    (abs_nonneg _)).trans_eq ?_
  ring

theorem doubled_test {ε : ℝ} (h : k.UnitAt ε) (x : Space) : TestKernel (doubled k x) :=
  ⟨(doubled_ok k h x).1,(doubled_ok k h x).2.1,(doubled_ok k h x).2.2.le⟩

theorem doubled_displace (k : MaxwellGroup.Kernel) (x y z : Space) :
    doubled k (x+y) (z+y) = doubled k x z := by
  rw [show z+y = x+y+(z-x) by abel,doubled_translation,
    ← doubled_translation k x (z-x),add_sub_cancel]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

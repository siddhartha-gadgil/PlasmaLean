/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniformNormal

/-! # Uniform light-cone comparison and Maxwell response -/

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

theorem uniform_cone (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K K' : Space → ℝ} {y : Space}, TestKernel K → TestKernel K' →
        (∀ z, K' (z+y) = K z) → ∀ t ∈ Icc 0 T, Cover r A X y F t →
        |1 / (4 * Real.pi) * lightCone K' t c b f -
          1 / (4 * Real.pi) * lightCone K t c b f| ≤ Z + W * spread K F t := by
  obtain ⟨Y,py,j⟩ := uniform_normal pm q e cc (A:=A) C S ρ
  obtain ⟨B₀,p₀,z⟩ := uniform_tangent pm q e C A S
  refine ⟨|1/(4*Real.pi)| * (Y+(B₀+B₀)),by positivity,?_⟩
  intro rate h L sl G J
  obtain ⟨W,pw,bnd⟩ := j h L sl G J
  obtain ⟨U,pu,v⟩ := z h L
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

theorem uniform_scalar (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (C S ρ : ℝ) (e : Space) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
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
  obtain ⟨Y,py,j⟩ := uniform_cone pm q (electric_smooth pm q e) (charge_cont pm q e) (A:=A) C S ρ
  obtain ⟨B₀,_,z⟩ := uniform_cone (c:=0) pm q (magnetic_smooth pm q e)
    (fun _ => continuous_const) (A:=A) C S ρ
  refine ⟨max Y B₀,py.trans (le_max_left ..),?_⟩
  intro rate h L sl G J
  obtain ⟨W,pw,bnd⟩ := j h L sl G J
  obtain ⟨U,_,v⟩ := z h L sl G J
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

theorem uniform_response (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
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
  choose Y _ j using fun i => uniform_scalar pm q (A:=A) C S ρ (e i)
  refine ⟨3*‖Y‖,by positivity,?_⟩
  intro rate h L sl G J
  choose W _ bnd using fun i => j i h L sl G J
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

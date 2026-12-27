/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpPair

/-! # Compatible kinetic solutions in both phase norms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
    {F : ℝ → Total → Total} {G : ℝ → Square → Square} {K L : ℝ≥0} {T ρ : ℝ}

theorem streaming_two : Streaming (transport m q pm D H 2) :=
  ⟨transport_self m q pm D H 2, transport_trans m q pm D H 2,
    transport_continuous m q pm D H 2 (by simp)⟩

theorem agree_carry (ρ s t : ℝ) {x : Total} {y : Square} (a : ⇑x =ᵐ[ν] ⇑y) :
    ⇑(carry (transport m q pm D H 1) ρ s t x) =ᵐ[ν]
    ⇑(carry (transport m q pm D H 2) ρ s t y) := by
  rw [carried,carried]
  filter_upwards [Lp.coeFn_smul (survival ρ t s) (transport m q pm D H 1 s t x),
    Lp.coeFn_smul (survival ρ t s) (transport m q pm D H 2 s t y),
    transport_ae m q pm D H 1 s t x,transport_ae m q pm D H 2 s t y,
    (Species.preserves m q pm D H t s).quasiMeasurePreserving.ae a] with z r j u v e
  rw [r,j,Pi.smul_apply,Pi.smul_apply,u,v,Function.comp_apply,Function.comp_apply,e]

theorem agree_moving (ρ : ℝ) (h : Compatible F G) :
    Compatible (moving (transport m q pm D H 1) ρ F) (moving (transport m q pm D H 2) ρ G) :=
  fun t _ _ a => agree_carry m q pm D H ρ t 0 (h t _ _ (agree_carry m q pm D H ρ 0 t a))

/-- Every L¹ solution from compatible data and gains has a matching L² solution,
with agreement at each time in the prescribed interval. -/
theorem square_solution (a : Gain F K T) (b : Gain G L T) (h : Compatible F G)
    (p : 0 ≤ T) {x : Total} {y : Square} (init : ⇑x =ᵐ[ν] ⇑y) {f : ℝ → Total}
    (e : Solves (transport m q pm D H 1) ρ F x T f) :
    ∃ g, Solves (transport m q pm D H 2) ρ G y T g ∧
      ∀ t ∈ Icc 0 T, ⇑(f t) =ᵐ[ν] ⇑(g t) := by
  have c := streaming m q pm D H
  have d := streaming_two m q pm D H
  obtain ⟨u,v,l,r,w⟩ := paired_path (agree_moving m q pm D H ρ h)
    (a.moving c ρ) (b.moving d ρ) p init
  refine ⟨_,r.physical b d,?_⟩
  intro t ht
  rw [Solves.unique a c e (l.physical a c) ht]
  exact agree_carry m q pm D H ρ 0 t (w t)

theorem solutions_agree (a : Gain F K T) (b : Gain G L T) (h : Compatible F G)
    {x : Total} {y : Square} (init : ⇑x =ᵐ[ν] ⇑y) {f : ℝ → Total} {g : ℝ → Square}
    (e : Solves (transport m q pm D H 1) ρ F x T f)
    (r : Solves (transport m q pm D H 2) ρ G y T g) :
    ∀ t ∈ Icc 0 T, ⇑(f t) =ᵐ[ν] ⇑(g t) := by
  intro t ht
  obtain ⟨v,d,w⟩ := square_solution m q pm D H a b h (ht.1.trans ht.2) init e
  rw [Solves.unique b (streaming_two m q pm D H) r d ht]
  exact w t ht

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSource

/-! # Uniform momentum tail estimates for all runs of one source law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Real Metric
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped ENNReal NNReal

variable {q : Fin 6 → ℝ} {T ρ M N P A s : ℝ} {G : ℝ → Cell → Cell}

/-- One coefficient for all approximating runs with the same gain and
constant shift, even if the stored Lipschitz witnesses vary by run. -/
theorem source_uniform (G : ℝ → Cell → Cell) (ρ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : Fin 6 → ℝ} {T M N P A s : ℝ}
      (a : Source q T ρ M N P G), P ≤ A → s ∈ Icc 0 T → ∀ f : Total,
      ∀ᵐ x, mass A (a.spatial s f - ρ • f) x ≤ B * mass A f x := by
  by_cases h : ∃ K : ℝ≥0, ∀ s, LipschitzWith K (G s)
  · obtain ⟨K,b⟩ := h
    exact ⟨K + |ρ|,add_nonneg K.coe_nonneg (abs_nonneg _),
      fun a j k f => source_mass_lip a j k f (b _)⟩
  · exact ⟨0,le_rfl,fun a => False.elim (h ⟨a.K,a.lip⟩)⟩

theorem source_set (a : Source q T ρ M N P G) (h : P ≤ A) (hs : s ∈ Icc 0 T) (f : Total)
    (D : Set Space) :
    (∫ x in D, mass A (a.spatial s f - ρ • f) x) ≤
      (↑a.K + |ρ|) * ∫ x in D, mass A f x := by
  rw [← integral_const_mul]
  exact integral_mono_ae (mass_int _ _).integrableOn ((mass_int _ _).integrableOn.const_mul _)
    (ae_restrict_of_ae (source_mass a h hs f))

theorem mass_change (A : ℝ) (f g : Total) :
    ∀ᵐ x, |mass A f x - mass A g x| ≤ mass A (f-g) x := by
  filter_upwards [(L1.integrable_coeFn f).prod_right_ae,
    (L1.integrable_coeFn g).prod_right_ae,Measure.ae_ae_of_ae_prod (Lp.coeFn_sub f g)]
      with x h i j
  rw [mass,mass,← integral_sub h.abs.integrableOn i.abs.integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  have a := (h.abs.sub i.abs).abs
  have b := (h.sub i).abs
  have e : Integrable (fun p => |(f-g : Total) (x,p)|) Species.μ := by
    refine b.congr ?_
    filter_upwards [j] with y k
    simp only [k,Pi.sub_apply]
  refine integral_mono_ae a.integrableOn e.integrableOn ?_
  filter_upwards [ae_restrict_of_ae j] with y k
  rw [k,Pi.sub_apply]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem mass_change_integral (A : ℝ) (f g : Total) :
    (∫ x, |mass A f x - mass A g x|) ≤ ‖f-g‖ :=
  (integral_mono_ae ((mass_int A f).sub (mass_int A g)).abs (mass_int A (f-g))
    (mass_change A f g)).trans (mass_le A (f-g))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail

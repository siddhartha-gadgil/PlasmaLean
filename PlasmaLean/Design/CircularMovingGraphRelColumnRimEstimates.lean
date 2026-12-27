/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimBoth

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem lift {η : ℝ} (h : 0 < η) {F : Y → ℝ} (m : Integrable F) :
    let J := fun x : Y × Y => F x.1 * rectangle η η (x.2-x.1)
    Integrable J ∧ (∫ x, J x) = ∫ x, F x := by
  intro J
  have a := measurePreserving_prod_sub (volume : Measure Y) (volume : Measure Y)
  refine ⟨a.integrable_comp_of_integrable (m.mul_prod (rectangle_integrable h h)),?_⟩
  rw [Measure.volume_eq_prod]
  refine (a.integral_comp (MeasurableEquiv.shearSubRight Y).measurableEmbedding
    (fun z => F z.1 * rectangle η η z.2)).trans ?_
  rw [integral_prod_mul,rectangle_integral h h,mul_one]

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem estimates (i : Fin 6) (α : ℝ) {P₀ : ℝ} (p : 1 ≤ P₀) (wide : L+1 ≤ P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε η : ℝ, ∀ v : ℝ → ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ ε^2/2 →
    Variation.Weight ε v → ∀ z : ℝ, 1/η ≤ z → ∃ J : Y × Y → ℝ,
      Integrable J ∧ (∀ x, 0 ≤ J x) ∧ (∫ x, J x) ≤ C*(1+log (1/ε)) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Y × Y,
        |fderiv ℝ (ringCut z P₀ (2*η)) x.1 (speciesFlow r i t x.1)| *
        Variation.base v x.1 * rectangle η η (x.2-x.1) *
        phi (Multiplier.depth α η x.1) (increment η (speciesPhase r i t) x) ≤ J x ∧
        ringCut z P₀ (2*η) x.1 * Variation.base v x.1 * rectangle η η (x.2-x.1) ≤ J x := by
  obtain ⟨C,c,a⟩ := Radial.bound
  let A := max 1 (‖charges e i‖ * ((D+drivenEnvelope e M P D T par)+(D+drivenEnvelope e M P D T par)))
  have q : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  have m := (Variation.species_slot r i 0).nonneg
  have f := factor_pos m p c q
  refine ⟨factor r.C P₀ C A * Radial.budget P₀,mul_nonneg f (budget_nonneg _),
    fun ε η v pe le h s w z k => ?_⟩
  obtain ⟨u,g,b⟩ := profile w pe le p
  have j : 0 < 2*η := by positivity
  obtain ⟨gu,mu⟩ := envelope_mass g pe le j (by linarith)
  obtain ⟨gi,mi⟩ := lift h (gu.const_mul (factor r.C P₀ C A))
  refine ⟨_,gi,fun x => mul_nonneg (mul_nonneg f (mul_nonneg (beta_pos _).le
    (cover_pos g j _))) (rectangle_nonneg h h _),?_,fun t ht x => ?_⟩
  · rw [mi,integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left mu f
  by_cases y : ‖x.2-x.1‖ ≤ η
  · have i₀ : ‖speciesFlow r i t x.1‖ ≤ A :=
      velocity_bound e i (fun z => (signal_bound r t ht z).1) (fun z => (signal_bound r t ht z).2) _
    obtain ⟨u₁,u₂⟩ := both (Variation.species_slot r i t) h (by nlinarith) p wide k c a g b α y i₀
    rw [mul_right_comm _ (rectangle _ _ _)]
    exact ⟨mul_le_mul_of_nonneg_right u₁ (rectangle_nonneg h h _),
      mul_le_mul_of_nonneg_right u₂ (rectangle_nonneg h h _)⟩
  simp [(Variation.kernel_rectangle h).off _ (lt_of_not_ge y)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim

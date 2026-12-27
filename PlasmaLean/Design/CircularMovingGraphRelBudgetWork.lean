/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetWeights

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

theorem current_work (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : Kernel)
    (U : MaxwellGroup.State) (w : Total) :
    (∫ x, inner ℂ (k.observe U x) (current m q pm w x)).re =
    ∫ z, w z * (q z.2.1 * ⟪readE (k.observe U z.1),V (m z.2.1) z.2.2⟫) ∂ν := by
  have i := weighted_int m q pm w
  have j : Integrable (fun z : Phase => inner ℂ (k.observe U z.1) (Species.weighted m q w z)) ν := by
    apply (i.norm.const_mul (k.size * ‖U‖)).mono'
      (((k.observe_smooth U).continuous.comp continuous_fst).aestronglyMeasurable.inner
        i.aestronglyMeasurable)
    filter_upwards with z
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (k.observe_bound U z.1)
      (norm_nonneg _))
  have e : (∫ x, inner ℂ (k.observe U x) (current m q pm w x)) =
      ∫ z, inner ℂ (k.observe U z.1) (Species.weighted m q w z) ∂ν := by
    rw [integral_prod _ j]
    apply integral_congr_ae
    filter_upwards [i.prod_right_ae,current_eq m q pm w] with x hx e
    exact (congrArg (inner ℂ (k.observe U x)) e).trans (integral_inner hx _).symm
  rw [e,← RCLike.re_to_complex,← integral_re j]
  apply integral_congr_ae
  filter_upwards with z
  unfold Species.weighted Species.weight
  rw [← Complex.coe_smul,inner_smul_right,← Complex.coe_smul,inner_smul_right]
  simp [electric_read]


variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r


theorem momentum_budget (e : Space) {t : ℝ} (ht : t ∈ Icc 0 T) :
    moment (momentum e) t (f t) = moment (momentum e) 0 x₀ +
      (∫ v in (0:ℝ)..t, moment (momentum e) v (a.net h δ v (f v))) +
      ∫ v in (0:ℝ)..t, ∫ z, f v z * ⟪e,(Flight.force (m z.2.1) (q z.2.1)
        (E k p u) (B k p D u) v (z.1,z.2.2)).2⟫ ∂ν := by
  rw [r.test_identity (φ := momentum e) (fun _ => ((innerSL ℝ e).comp pp).contDiff) ht]
  simp only [moment,eval,momentum_stream]

theorem energy_budget (t : Window T) :
    ‖u t‖^2/2 + moment (energy m) t (f t) =
      ‖u₀‖^2/2 + moment (energy m) 0 x₀ +
        ∫ v in (0:ℝ)..t.val, moment (energy m) v (a.net h δ v (f v)) := by
  have eq := r.test_identity (smooth_energy m pm) t.property
  have j := r.evolution.field.balance t
  have w : (‖u t‖^2 - ‖u₀‖^2) = - (∫ v in (0:ℝ)..t.val,
      2 * moment (stream m q (E k p u) (B k p D u) (energy m)) v (f v)) := by
    rw [j]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le t.property.1] at hv
    have b := Icc_subset_Icc_right t.property.2 hv
    simp only [projIcc_of_mem p b,moment,eval,energy_stream m q pm,E,sample]
    exact congrArg (2 * ·) (current_work m q pm k (u ⟨v,b⟩) (f v))
  rw [intervalIntegral.integral_const_mul] at w
  linarith

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

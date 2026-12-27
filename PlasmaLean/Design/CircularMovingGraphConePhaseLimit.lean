/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConePhaseCut

/-! # Weighted phase inequalities and the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T : ℝ} {η : ℕ → Tangent → ℝ}

namespace Box

def clip (d : Box) {χ : Tangent → ℝ} (tc : TangentTest χ) : Box where
  val s z x := χ x / beta x * d.val s z x
  bound := d.bound
  nonneg s z x := mul_nonneg (div_nonneg (tc.2.2 x).1 (exp_pos _).le) (d.nonneg s z x)
  le s z x := (mul_le_of_le_one_left (d.nonneg s z x)
    ((div_le_one (exp_pos _)).mpr (tc.2.2 x).2.1)).trans (d.le s z x)
  meas := ((tc.1.continuous.measurable.comp measurable_snd.snd).div
    (beta_smooth.continuous.measurable.comp measurable_snd.snd)).mul d.meas

variable (d : Box) (ct : ∀ n, TangentTest (η n))
    (lim : ∀ x, Tendsto (fun n => η n x) atTop (𝓝 (beta x)))

theorem clip_column {χ} (tc : TangentTest χ) (s z) :
    (d.clip tc).column s z = ∫ x, χ x*d.val s z x := by
  apply integral_congr_ae
  filter_upwards with x
  change beta x * (χ x / beta x * d.val s z x) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (show beta x ≠ 0 from (exp_pos _).ne')]

theorem clip_le {χ} (tc : TangentTest χ) (s z) :
    (d.clip tc).column s z ≤ d.column s z := by
  rw [clip_column]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (tc.2.2 x).1 (d.nonneg _ _ _)) (d.integ s z)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (tc.2.2 x).2.1 (d.nonneg _ _ _))

include lim in
theorem clip_limit (s z) :
    Tendsto (fun n => (d.clip (ct n)).column s z) atTop (𝓝 (d.column s z)) := by
  simp_rw [clip_column]
  apply tendsto_integral_of_dominated_convergence _ _ (d.integ s z)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ((ct n).2.2 x).1 (d.nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right ((ct n).2.2 x).2.1 (d.nonneg _ _ _)
  · exact ae_of_all _ fun x => (lim x).mul_const _
  exact fun n => ((ct n).1.continuous.measurable.mul (d.section_meas s z)).aestronglyMeasurable

include lim in
theorem clip_mass (s) (i : Integrable (d.column s)) :
    Tendsto (fun n => (d.clip (ct n)).mass s) atTop (𝓝 (d.mass s)) := by
  apply tendsto_integral_of_dominated_convergence _ _ i
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg ((d.clip (ct n)).col_pos _ _)]
    exact d.clip_le _ s z
  · exact ae_of_all _ fun z => d.clip_limit ct lim s z
  exact fun n => ((d.clip (ct n)).col_meas.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
end Box

/-- The limit requires no spatial decay of the discrepancy beyond the
normal wedge and the uniform box bound. The same right side must bound
all compact tangent tests, e.g. after the speed and slope estimates. -/
theorem WeakMass.of_compact {d : Box} {g : ℝ → ℝ} (wd : d.Wedge T)
    (law : ∀ χ : Tangent → ℝ, ∀ tc : TangentTest χ,
      WeakMass T (d.clip tc).mass g) : WeakMass T d.mass g := by
  obtain ⟨η,ct,lim⟩ := compact_tests
  intro ψ c k p
  have b := (d.mass_integrable wd).continuousOn_mul c.continuous.continuousOn isCompact_Icc
  have j : Tendsto (fun n => ∫ t in Icc 0 T, ψ t * (d.clip (ct n)).mass t)
      atTop (𝓝 (∫ t in Icc 0 T, ψ t * d.mass t)) := by
    apply tendsto_integral_of_dominated_convergence _ _ b
    · intro n
      filter_upwards [d.wedge_bound wd] with s w
      rw [Box.mass,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (p s) (integral_nonneg ((d.clip (ct n)).col_pos s)))]
      exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (ae_of_all _ ((d.clip (ct n)).col_pos s)) w.1
        (ae_of_all _ (d.clip_le (ct n) s))) (p _)
    · filter_upwards [d.wedge_bound wd] with s w
      exact (d.clip_mass ct lim s w.1).const_mul _
    exact fun n => c.continuous.aestronglyMeasurable.mul
      ((d.clip (ct n)).col_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  exact le_of_tendsto' j fun n => law _ (ct n) ψ c k p

theorem PhaseLaw.of_compact {d a : Box} {C M : ℝ} {b : ℝ → ℝ} (wd : d.Wedge T)
    (H : ℝ → ℝ → ℝ)
    (variation : ∀ᵐ t ∂volume.restrict (Icc 0 T), IntegrableOn (H t) (Icc (-T) T) ∧
      (∀ᵐ z ∂volume.restrict (Icc (-T) T), 0 ≤ H t z) ∧
      (∫ z in Icc (-T) T, H t z) ≤ C*M*b t)
    (law : ∀ χ : Tangent → ℝ, ∀ tc : TangentTest χ,
      WeakMass T (d.clip tc).mass (fun t => C*d.mass t + C*(∫ z, H t z*a.column t z))) :
    PhaseLaw T C M a d b :=
  ⟨H,variation,WeakMass.of_compact wd law⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

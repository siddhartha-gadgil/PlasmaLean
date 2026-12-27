/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceBulk

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

/-- Uniform bulk convergence, together with arbitrary planar replacements
having finite source bound B depending on the accuracy, suffices. -/
theorem thin_uniform {K : Set Space} {T v R : ℝ} {W : ℕ → Space × ℝ → ℝ}
    (mk : MeasurableSet K) (hv : v < 1) (pv : 0 ≤ v) (pt : 0 ≤ T)
    (hz : ∀ x ∈ K, |x 2|+T ≤ R)
    (m : ∀ j, Measurable (W j)) (p : ∀ j q, 0 ≤ W j q)
    (mass : ∀ j, ∀ x ∈ K, Integrable (W j) (cylinder x T))
    (bulk : ∀ a : ℝ, 0 < a → ∀ᶠ j in atTop, ∀ x ∈ K,
      (∫ q, W j q ∂cylinder x T) ≤ a)
    (approx : ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ x ∈ K,
      ∃ (U : Space × ℝ → ℝ) (F : Space × ℝ → Space)
        (G : Space × ℝ → ℝ) (g : ℝ × ℝ → ℝ),
      Inputs x T v U F 0 G ∧ (∀ᵐ q ∂cylinder x T, |G q| ≤ B) ∧
      IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R) ∧
      (∀ t ∈ Icc 0 T, Integrable (plane g x t)) ∧ flatCost T R g ≤ a ∧
      (∀ᵐ q ∂cylinder x T, |U q - W j q| ≤ g (q.2,q.1 2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ q ∂volume.restrict (K ×ˢ Icc 0 T), |discrepancy (W j) q| ≤ ε := by
  intro ε pe
  let a := (1-v)*ε/5
  have pa : 0 < a := div_pos (mul_pos (sub_pos.mpr hv) pe) (by norm_num)
  obtain ⟨B,pb,l⟩ := approx a pa
  let V := volume.real (ball (0:Space) T)
  have pn : 0 ≤ V := measureReal_nonneg
  let h := a/(1+V*B)
  have ph : 0 < h := by unfold h; positivity
  have tiny : h*(V*B) ≤ a := by
    have e : h*(1+V*B) = a := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [l,bulk (a*h) (mul_pos pa ph)] with j hj bj
  have s : ∀ᵐ x ∂volume.restrict K, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      |discrepancy (W j) (x,t)| ≤ ε := by
    filter_upwards [ae_restrict_mem mk] with x hx
    obtain ⟨U,F,G,g,r,b,i,y,c,u⟩ := hj x hx
    filter_upwards [r.thin_upgrade hv ph pv pt pb b (mass j x hx) (p j) (hz x hx) i y u] with t ht
    have pos : 0 ≤ discrepancy (W j) (x,t) := integral_nonneg fun _ => p j _
    rw [abs_of_nonneg pos]
    have z : volume.real (ball x T) = V := by
      exact congrArg ENNReal.toReal (Measure.addHaar_ball_center volume x T)
    rw [z] at ht
    have e := (div_le_iff₀ ph).mpr (bj x hx)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
    have q : (1+v)*a ≤ 2*a :=
      mul_le_mul_of_nonneg_right (by linarith) pa.le
    have ar : (1-v)*ε = 5*a := by unfold a; ring
    linarith only [ht,q,mul_le_mul_of_nonneg_left e (show 0 ≤ 1+v by positivity),ar,tiny,c]
  change ∀ᵐ q ∂(volume.prod volume).restrict (K ×ˢ Icc 0 T), _
  rw [← Measure.prod_restrict,Measure.ae_prod_iff_ae_ae
    (measurableSet_le (show Measurable (fun q => |discrepancy (W j) q|) from
      continuous_abs.measurable.comp (discrepancy_meas (m j))) measurable_const)]
  exact s

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral

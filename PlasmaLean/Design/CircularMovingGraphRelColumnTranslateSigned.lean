/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateScale

/-! # Weighted cancellation estimates in first and second powers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η δ M : ℝ}
  {J : ℝ → Y → ℝ}

private theorem square_bound {w g : Y → ℝ}
    (mw : Measurable w) (iw : Integrable w) (pw : ∀ x, 0 ≤ w x)
    (mg : Measurable g) (sq : Integrable (fun u => w u * |g u|^2)) :
    Integrable (fun u => w u * |g u|) ∧
    (∫ u, w u * |g u|)^2 ≤ (∫ u, w u) * ∫ u, w u * |g u|^2 := by
  let v (u) := √(w u)
  have mv : Measurable v := mw.sqrt
  have eq (u) : v u ^ 2 = w u := Real.sq_sqrt (pw u)
  have m : Measurable (fun u => v u * |g u|) := by
    simp only [← Real.norm_eq_abs]
    exact mv.mul mg.norm
  have l : MemLp v 2 volume :=
    (memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mpr (by simpa only [eq])
  have r : MemLp (fun u => v u * |g u|) 2 volume :=
    (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
      (by simpa only [mul_pow,eq])
  have p (u) : v u * (v u * |g u|) = w u * |g u| := by rw [← mul_assoc,← pow_two,eq]
  exact ⟨by simpa only [Pi.mul_def,p] using l.integrable_mul r,
    by simpa only [p,mul_pow,eq] using
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq l r⟩

/-- Jensen's estimate with the kernel mass bounded above. The integrand
may be signed or dominated by a positive envelope depending on the scale. -/
theorem signed_bound {w g h : Y → ℝ}
    (mw : Measurable w) (iw : Integrable w) (pw : ∀ x, 0 ≤ w x)
    (mass : (∫ u, w u) ≤ M) (mg : Measurable g) (mh : Measurable h)
    (le : ∀ᵐ u, |h u| ≤ w u * |g u|) (hn : n = 1 ∨ n = 2)
    (i : Integrable (fun u => w u * |g u|^n)) :
    Integrable h ∧ |∫ u, h u|^n ≤ (M+1) * ∫ u, w u * |g u|^n := by
  have z := (integral_nonneg pw).trans mass
  have b (a : Integrable (fun u => w u * |g u|)) :
      Integrable h ∧ |∫ u, h u| ≤ ∫ u, w u * |g u| := by
    have t := a.mono' mh.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using le)
    exact ⟨t,abs_integral_le_integral_abs.trans (integral_mono_ae t.abs a le)⟩
  rcases hn with rfl|rfl
  · simp only [pow_one] at i ⊢
    obtain ⟨u,l⟩ := b i
    exact ⟨u,l.trans (le_mul_of_one_le_left
      (integral_nonneg fun u => mul_nonneg (pw u) (abs_nonneg _)) (by linarith))⟩
  obtain ⟨a,l⟩ := square_bound mw iw pw mg i
  obtain ⟨u,r⟩ := b a
  exact ⟨u,(pow_le_pow_left₀ (abs_nonneg _) r 2).trans
    (l.trans (mul_le_mul_of_nonneg_right (by linarith : (∫ u, w u) ≤ M+1)
      (integral_nonneg fun x => mul_nonneg (pw x) (sq_nonneg _))))⟩

/-- Vanishing of a signed average whose absolute integrand is controlled
by translation increments. This covers both the scalar and angular errors. -/
theorem Shrinking.signed (w : Shrinking J M) (hn : n = 1 ∨ n = 2)
    (m : MeasurableSet K) (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K)))
    {D : ℝ → (ℝ × Y) → Y → ℝ}
    (mh : ∀ δ > 0, Measurable (Function.uncurry (D δ)))
    (b : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K,
      ∀ᵐ u, |D δ z u| ≤ J δ u * |F (shift z u) - F z|) :
    (∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ᵐ z ∂volume.restrict K, Integrable (D δ z)) ∧
      IntegrableOn (fun z => |∫ u, D δ z u| ^ n) K) ∧
    Tendsto (fun δ => ∫ z in K, |∫ u, D δ z u| ^ n) (𝓝[>] 0) (𝓝 0) := by
  have pn : 0 < n := by omega
  have a : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ᵐ z ∂volume.restrict K, Integrable (D δ z)) ∧
      IntegrableOn (fun z => |∫ u, D δ z u| ^ n) K ∧
      (∫ z in K, |∫ u, D δ z u| ^ n) ≤
        (M+1) * ∫ z in K, ∫ u, J δ u * |F (shift z u) - F z| ^ n := by
    filter_upwards [w.product pn m mf e i,b,self_mem_nhdsWithin] with δ prod hb pd
    have d : 0 < δ := pd
    have up : ∀ᵐ z ∂volume.restrict K, Integrable (D δ z) ∧
        |∫ u, D δ z u| ^ n ≤ (M+1) * ∫ u, J δ u * |F (shift z u) - F z| ^ n := by
      filter_upwards [prod.prod_right_ae,hb] with z v j
      exact signed_bound (w.measurable _ d) (w.integrable _ d) (w.nonneg _ d) (w.mass _ d)
        ((mf.comp (shift_cont.measurable.comp (measurable_const.prodMk measurable_id))).sub
          measurable_const)
        ((mh δ d).comp (measurable_const.prodMk measurable_id)) j hn v
    have a₀ : Measurable (fun z => |∫ u, D δ z u| ^ n) := by
      simp only [← Real.norm_eq_abs]
      exact (mh _ d).stronglyMeasurable.integral_prod_right.measurable.norm.pow_const _
    have a₁ := prod.integral_prod_left.const_mul (M+1)
    have a₂ : IntegrableOn (fun z => |∫ u, D δ z u| ^ n) K :=
      a₁.mono' a₀.aestronglyMeasurable (up.mono fun z u => by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact u.2)
    refine ⟨up.mono fun _ v => v.1,a₂,?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae a₂ a₁ (up.mono fun _ v => v.2)
  refine ⟨a.mono fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  have t := (w.tendsto pn m mf e i).const_mul (M+1)
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      pow_nonneg (abs_nonneg _) _) (a.mono fun _ u => u.2.2)

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

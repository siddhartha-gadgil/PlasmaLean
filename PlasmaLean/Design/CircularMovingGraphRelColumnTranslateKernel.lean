/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslate

/-! # Vanishing weighted translation errors for shrinking kernels of bounded mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η δ M : ℝ}
  {J : ℝ → Y → ℝ}

/-- Kernels require only a uniform mass bound and support of radius δ.
The mass may depend on the aspect ratio. -/
structure Shrinking (J : ℝ → Y → ℝ) (M : ℝ) : Prop where
  bound : 0 ≤ M
  measurable : ∀ δ > 0, Measurable (J δ)
  integrable : ∀ δ > 0, Integrable (J δ)
  nonneg : ∀ δ > 0, ∀ u, 0 ≤ J δ u
  off : ∀ δ > 0, ∀ u, δ < ‖u‖ → J δ u = 0
  mass : ∀ δ > 0, (∫ u, J δ u) ≤ M

namespace Shrinking

variable (w : Shrinking J M)

/-- An arbitrarily small uniform bound on the translation increment
converts into a bound for the product integral, including integrability. -/
theorem estimate (w : Shrinking J M) (hn : 0 < n) (m : MeasurableSet K)
    (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K))) {a : ℝ} (pa : 0 < a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Integrable (Function.uncurry (fun z u => J δ u * increment n F z u))
        ((volume.restrict K).prod volume) ∧
      (∫ z in K, ∫ u, J δ u * increment n F z u) ≤ M*a := by
  obtain ⟨g,t⟩ := local_power hn m e i
  obtain ⟨r,pr,b⟩ := Metric.mem_nhds_iff.mp (t.eventually (gt_mem_nhds pa))
  filter_upwards [Ioo_mem_nhdsGT (lt_min e pr)] with δ h
  obtain ⟨d,f⟩ := h
  let φ (z : ℝ × Y) (u : Y) := J δ u * increment n F z u
  have mf' : StronglyMeasurable (Function.uncurry φ) :=
    (((w.measurable _ d).comp measurable_snd).mul (increment_meas n mf)).stronglyMeasurable
  have pos (z : ℝ × Y) (u : Y) : 0 ≤ φ z u :=
    mul_nonneg (w.nonneg _ d _) (increment_nonneg ..)
  have low (u : Y) : 0 ≤ ∫ z in K, φ z u := integral_nonneg (fun _ => pos _ _)
  have up (u : Y) : (∫ z in K, φ z u) ≤ J δ u * a := by
    unfold φ
    rw [integral_const_mul]
    rcases le_or_gt ‖u‖ δ with h|h
    · exact mul_le_mul_of_nonneg_left
        (le_of_lt (b (mem_ball_zero_iff.mpr (h.trans_lt (lt_min_iff.mp f).2))))
        (w.nonneg _ d _)
    simp [w.off _ d _ h]
  have j := (w.integrable _ d).mul_const a
  have io : Integrable (fun u => ∫ z in K, φ z u) :=
    j.mono' mf'.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (low u)]; exact up u)
  have valid : Integrable (Function.uncurry φ) ((volume.restrict K).prod volume) := by
    rw [integrable_prod_iff' mf'.aestronglyMeasurable]
    constructor
    · filter_upwards with u
      rcases le_or_gt ‖u‖ δ with hu|hu
      · exact (g u (hu.trans (lt_min_iff.mp f).1.le)).const_mul (J δ u)
      simp [Function.uncurry,φ,w.off _ d _ hu]
    · simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (pos _ _)]
      exact io
  refine ⟨valid,?_⟩
  change (∫ z in K, ∫ u, φ z u) ≤ M*a
  rw [integral_integral_swap valid]
  refine (integral_mono io j up).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (w.mass _ d) pa.le

theorem product (w : Shrinking J M) (hn : 0 < n) (m : MeasurableSet K)
    (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Integrable
      (Function.uncurry (fun z u => J δ u * increment n F z u))
      ((volume.restrict K).prod volume) :=
  (w.estimate hn m mf e i one_pos).mono fun _ h => h.1

theorem tendsto (w : Shrinking J M) (hn : 0 < n) (m : MeasurableSet K)
    (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K))) :
    Tendsto (fun δ => ∫ z in K, ∫ u, J δ u * |F (shift z u) - F z|^n)
      (𝓝[>] 0) (𝓝 0) := by
  have pm := w.bound
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ha.trans_le (integral_nonneg fun z => integral_nonneg fun u =>
      mul_nonneg (w.nonneg δ hδ _) (increment_nonneg ..))
  · intro a ha
    have p : 0 < a/(M+1) := by positivity
    filter_upwards [w.estimate hn m mf e i p] with δ hu
    exact hu.2.trans_lt (by rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith)

end Shrinking

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateSigned

/-! # First-order convolution errors with localized increment estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η δ M L a : ℝ}
    {D : ℝ → (ℝ × Y) → Y → ℝ} {V : (ℝ × Y) → Y → Y} {b : ℝ × Y → Y}

/-- Convergence of the signed error and existence of both integrals for
all sufficiently small positive convolution scales. -/
structure Vanishes (K : Set (ℝ × Y)) (n : ℕ) (D : ℝ → (ℝ × Y) → Y → ℝ) : Prop where
  defined : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∀ᵐ z ∂volume.restrict K, Integrable (D δ z)) ∧
    IntegrableOn (fun z => |∫ u, D δ z u|^n) K
  limit : Tendsto (fun δ => ∫ z in K, |∫ u, D δ z u|^n) (𝓝[>] 0) (𝓝 0)

theorem Vanishes.product {I : Set ℝ} {A : Set Y} (h : Vanishes (I ×ˢ A) n D) :
    Tendsto (fun δ => ∫ t in I, ∫ y in A, |∫ u, D δ (t,y) u|^n) (𝓝[>] 0) (𝓝 0) := by
  apply h.limit.congr'
  filter_upwards [h.defined] with δ j
  exact setIntegral_prod (fun z => |∫ u, D δ z u|^n) j.2

theorem bounded_collar (m : Measurable F) (k : IsCompact K)
    (h : ∀ᵐ z ∂volume.restrict (cthickening η K), |F z| ≤ M) (n : ℕ) :
    MemLp F n (volume.restrict (cthickening η K)) := by
  have : IsFiniteMeasure (volume.restrict (cthickening η K)) :=
    isFiniteMeasure_restrict.mpr k.cthickening.measure_lt_top.ne
  exact MemLp.of_bound m.aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using h)

/-- The form needed after subtracting the zero mean of the reflected
coefficient against the derivative of the mollifier. -/
def correction (a : ℝ) (V : (ℝ × Y) → Y → Y) (F : ℝ × Y → ℝ)
    (δ : ℝ) (z : ℝ × Y) (u : Y) :=
  fderiv ℝ (rectangle (a*δ) δ) u (V z u) * (F (shift z u) - F z)

theorem derivative_meas (mv : Measurable (Function.uncurry V)) (a δ : ℝ) :
    Measurable (Function.uncurry (fun z u => fderiv ℝ (rectangle (a*δ) δ) u (V z u))) := by
  have c : Continuous (fun p : Y × Y => fderiv ℝ (rectangle (a*δ) δ) p.1 p.2) :=
    (((rectangle_smooth ..).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_snd
  exact c.measurable.comp (measurable_snd.prodMk mv)

/-- The two-point increment need not be the difference of one globally
Lipschitz field. In particular a bounded step factor at the center may
multiply a momentum difference. -/
theorem derivative (hn : n = 1 ∨ n = 2) (m : MeasurableSet K)
    (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K)))
    (pa : 0 < a) (ha : a ≤ 1) (mv : Measurable (Function.uncurry V))
    (pl : 0 ≤ L) (b : ∀ᵐ z ∂volume.restrict K,
      ∀ᵐ u, ‖u‖ ≤ η → ‖V z u‖ ≤ L * ‖u‖) :
    Vanishes K n (correction a V F) := by
  obtain ⟨C,pc,h⟩ := differential_envelope pa ha pl
  have g (δ : ℝ) (_ : 0 < δ) : Measurable (Function.uncurry (correction a V F δ)) :=
    (derivative_meas mv _ _).mul
      ((mf.comp shift_cont.measurable).sub (mf.comp measurable_fst))
  have estimate : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K, ∀ᵐ u,
      |correction a V F δ z u| ≤ envelope C δ u * |F (shift z u) - F z| := by
    filter_upwards [Ioc_mem_nhdsGT e] with δ d
    filter_upwards [b] with z j
    filter_upwards [j] with u l
    rw [correction,abs_mul]
    exact mul_le_mul_of_nonneg_right (h δ d.1 u _ (fun t => l (t.trans d.2))) (abs_nonneg _)
  obtain ⟨s,t⟩ := (envelope_shrinks pc).signed hn m mf e i g estimate
  exact ⟨s,t⟩

/-- The first-order commutator on a local region. Only increments at
fixed time and with center in that region enter the hypothesis. -/
theorem drift (hn : n = 1 ∨ n = 2) (m : MeasurableSet K) (mf : Measurable F) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K))) (pa : 0 < a) (ha : a ≤ 1)
    (mb : Measurable b) (pl : 0 ≤ L)
    (h : ∀ z ∈ K, ∀ u : Y, ‖u‖ ≤ η → ‖b z - b (shift z u)‖ ≤ L * ‖u‖) :
    Vanishes K n (fun δ z u => fderiv ℝ (rectangle (a*δ) δ) u
      (b z - b (shift z u)) * (F (shift z u) - F z)) :=
  derivative (V:=fun z u => b z - b (shift z u)) hn m mf e i pa ha
    ((mb.comp measurable_fst).sub (mb.comp shift_cont.measurable)) pl
    ((ae_restrict_mem m).mono fun z hz => ae_of_all _ fun u => h z hz u)

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

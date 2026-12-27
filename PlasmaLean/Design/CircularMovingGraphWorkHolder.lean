/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Field-current work in mixed spacetime norms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Reaction

open MeasureTheory

variable {X T : Type} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X}

private theorem mem {f : X → ℝ} {p : ℝ} (hp : 0 < p)
    (mf : Measurable f) (pf : ∀ x, 0 ≤ f x)
    (i : Integrable (fun x => f x ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  rw [← integrable_norm_rpow_iff mf.aestronglyMeasurable (by simp [hp]) (by simp),
    ENNReal.toReal_ofReal hp.le]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pf _)] using i

private theorem holder {f g : X → ℝ} {p q : ℝ}
    (h : p.HolderConjugate q) (mf : Measurable f) (mg : Measurable g)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (i : Integrable (fun x => f x ^ p) μ) (j : Integrable (fun x => g x ^ q) μ) :
    Integrable (fun x => f x * g x) μ ∧ (∫ x, f x * g x ∂μ) ≤
      (∫ x, f x ^ p ∂μ) ^ (1/p) * (∫ x, g x ^ q ∂μ) ^ (1/q) := by
  have a := mem h.pos mf pf i
  have b := mem h.symm.pos mg pg j
  have := h.ennrealOfReal
  exact ⟨a.integrable_mul b, integral_mul_le_Lp_mul_Lq_of_nonneg h
    (Filter.Eventually.of_forall pf) (Filter.Eventually.of_forall pg) a b⟩

private theorem mix {f g : X → ℝ} {p q : ℝ}
    (h : p.HolderConjugate q) (mf : Measurable f) (mg : Measurable g)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (i : Integrable f μ) (j : Integrable g μ) :
    Integrable (fun x => f x ^ (1/p) * g x ^ (1/q)) μ ∧
    (∫ x, f x ^ (1/p) * g x ^ (1/q) ∂μ) ≤ (∫ x, f x ∂μ) ^ (1/p) * (∫ x, g x ∂μ) ^ (1/q) := by
  have eq {u : X → ℝ} (pu : ∀ x, 0 ≤ u x) {r : ℝ} (pr : 0 < r) :
      (fun x => (u x ^ (1/r)) ^ r) = u := by
    funext x
    rw [← Real.rpow_mul (pu x), one_div, inv_mul_cancel₀ pr.ne', Real.rpow_one]
  have t := holder (μ := μ) (f := fun x => f x ^ (1/p)) (g := fun x => g x ^ (1/q))
    h (by fun_prop) (by fun_prop) (fun x => Real.rpow_nonneg (pf x) _)
    (fun x => Real.rpow_nonneg (pg x) _) (by rw [eq pf h.pos]; exact i)
    (by rw [eq pg h.symm.pos]; exact j)
  rwa [eq pf h.pos, eq pg h.symm.pos] at t

/-- Spatial interpolation and current pairing for the nonnegative field magnitude
and the high-speed absolute current. -/
theorem spatial_work {E U : X → ℝ} (me : Measurable E) (mu : Measurable U)
    (pe : ∀ x, 0 ≤ E x) (pu : ∀ x, 0 ≤ U x)
    (i : Integrable (fun x => E x ^ (2:ℝ)) μ)
    (j : Integrable (fun x => E x ^ (6:ℝ)) μ)
    (k : Integrable (fun x => U x ^ (5/4:ℝ)) μ)
    {A : ℝ} (a : (∫ x, E x ^ (2:ℝ) ∂μ) ≤ A) (b : (∫ x, U x ^ (5/4:ℝ) ∂μ) ≤ A) :
    Integrable (fun x => E x * U x) μ ∧
    (∫ x, E x * U x ∂μ) ≤ A ^ (17/20:ℝ) *
      ((∫ x, E x ^ (6:ℝ) ∂μ) ^ (1/3:ℝ)) ^ (9/20:ℝ) := by
  have p2 := fun x => Real.rpow_nonneg (pe x) (2:ℝ)
  have p6 := fun x => Real.rpow_nonneg (pe x) (6:ℝ)
  have p5 := fun x => Real.rpow_nonneg (pu x) (5/4:ℝ)
  have pa := (integral_nonneg p2).trans a
  have eq : (fun x => (E x ^ (2:ℝ)) ^ (1/(4:ℝ)) * (E x ^ (6:ℝ)) ^ (1/(4/3:ℝ))) =
      fun x => E x ^ (5:ℝ) := by
    funext x
    rw [← Real.rpow_mul (pe x), ← Real.rpow_mul (pe x), ← Real.rpow_add_of_nonneg (pe x)
        (by norm_num) (by norm_num)]
    norm_num
  have h := mix (show Real.HolderConjugate 4 (4/3) by rw [Real.holderConjugate_iff]; norm_num)
    (by fun_prop) (by fun_prop) p2 p6 i j
  rw [eq] at h
  obtain ⟨int, bd⟩ := holder (show Real.HolderConjugate 5 (5/4) by
    rw [Real.holderConjugate_iff]; norm_num) me mu pe pu h.1 k
  have d := h.2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg p2) a (by norm_num)) (Real.rpow_nonneg (integral_nonneg p6) _))
  refine ⟨int, bd.trans ?_⟩
  have hh := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (pe x) (5:ℝ))
    d (by norm_num : (0:ℝ) ≤ 1/5)
  refine (mul_le_mul hh (Real.rpow_le_rpow (integral_nonneg p5) b (by norm_num))
    (Real.rpow_nonneg (integral_nonneg p5) _) (le_trans
      (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (pe x) (5:ℝ)) _) hh)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg pa _) (Real.rpow_nonneg (integral_nonneg p6) _),
    ← Real.rpow_mul pa, ← Real.rpow_mul (integral_nonneg p6),
    ← Real.rpow_mul (integral_nonneg p6), mul_right_comm, ← Real.rpow_add_of_nonneg pa
      (by norm_num) (by norm_num)]
  norm_num

/-- Squared spatial L⁶ norm of the field on each time slice. -/
def fieldSix (μ : Measure X) (E : T × X → ℝ) (t : T) :=
  (∫ x, E (t,x) ^ (6:ℝ) ∂μ) ^ (1/3:ℝ)

/-- Spacetime work estimate. Take the time measure to be volume restricted to a
pulse interval, and the spatial measure to be volume restricted to the vessel. -/
theorem work_holder {ν : Measure T} [IsFiniteMeasure ν] [SFinite μ]
    {E U : T × X → ℝ} (me : Measurable E) (mu : Measurable U)
    (pe : ∀ z, 0 ≤ E z) (pu : ∀ z, 0 ≤ U z) {A Y : ℝ} (ha : 0 ≤ A) (py : 0 ≤ Y)
    (slices : ∀ᵐ t ∂ν, Integrable (fun x => E (t,x) ^ (2:ℝ)) μ ∧
      Integrable (fun x => E (t,x) ^ (6:ℝ)) μ ∧
      Integrable (fun x => U (t,x) ^ (5/4:ℝ)) μ ∧
      (∫ x, E (t,x) ^ (2:ℝ) ∂μ) ≤ A ∧ (∫ x, U (t,x) ^ (5/4:ℝ) ∂μ) ≤ A)
    (iz : Integrable (fieldSix μ E) ν) (z : (∫ t, fieldSix μ E t ∂ν) ≤ Y^2) :
    Integrable (fun z => E z * U z) (ν.prod μ) ∧
    (∫ z, E z * U z ∂ν.prod μ) ≤
      (ν.real Set.univ) ^ (11/20:ℝ) * A ^ (17/20:ℝ) * Y ^ (9/10:ℝ) := by
  have nz (t : T) : 0 ≤ fieldSix μ E t :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (pe (t,x)) _) _
  have mz : Measurable (fieldSix μ E) := by
    have m : StronglyMeasurable (fun z => E z ^ (6:ℝ)) := (by fun_prop : Measurable _).stronglyMeasurable
    exact (m.integral_prod_right' (ν := μ)).measurable.pow_const _
  have h := mix (show Real.HolderConjugate (20/9) (20/11) by
      rw [Real.holderConjugate_iff]; norm_num)
    mz measurable_const nz (fun _ => zero_le_one) iz (integrable_const (1:ℝ))
  norm_num [integral_const] at h
  have bs : ∀ᵐ t ∂ν, Integrable (fun x => E (t,x) * U (t,x)) μ ∧
      (∫ x, E (t,x) * U (t,x) ∂μ) ≤ A ^ (17/20:ℝ) * fieldSix μ E t ^ (9/20:ℝ) := by
    filter_upwards [slices] with t ht
    exact spatial_work (me.comp (measurable_const.prodMk measurable_id))
      (mu.comp (measurable_const.prodMk measurable_id)) (fun x => pe (t,x))
      (fun x => pu (t,x)) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  have mp : StronglyMeasurable (fun z => E z * U z) := (me.mul mu).stronglyMeasurable
  have ni (z) := mul_nonneg (pe z) (pu z)
  have int : Integrable (fun z => E z * U z) (ν.prod μ) := by
    refine (integrable_prod_iff mp.aestronglyMeasurable).mpr ⟨bs.mono fun _ hx => hx.1, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (ni _)]
    apply (h.1.const_mul (A ^ (17/20:ℝ))).mono'
      (mp.integral_prod_right' (ν := μ)).aestronglyMeasurable
    filter_upwards [bs] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => ni (t,x))]
    exact ht.2
  refine ⟨int, ?_⟩
  rw [integral_prod _ int]
  refine (integral_mono_ae int.integral_prod_left (h.1.const_mul (A ^ (17/20:ℝ)))
    (bs.mono fun _ ht => ht.2)).trans ?_
  rw [integral_const_mul]
  have y := Real.rpow_le_rpow (integral_nonneg nz) z (by norm_num : (0:ℝ) ≤ 9/20)
  rw [← Real.rpow_two, ← Real.rpow_mul py, show (2:ℝ)*(9/20) = 9/10 by norm_num] at y
  have f := h.2.trans (mul_le_mul_of_nonneg_right y (by positivity))
  have pa : 0 ≤ A ^ (17/20:ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_left f pa).trans_eq (by ring)

open Filter
open scoped Topology

/-- A spacetime estimate with the absolute velocity moment as current majorant
allows velocity truncations in the signed work to be removed. -/
theorem work_truncation {V : Type} [MeasurableSpace V] {ξ : Measure V} [SFinite ξ]
    {E : X → ℝ} {u : X × V → ℝ} {f : ℕ → X × V → ℝ} {g : X × V → ℝ}
    (me : Measurable E) (mu : Measurable u) (pe : ∀ x, 0 ≤ E x) (pu : ∀ z, 0 ≤ u z)
    (iu : ∀ᵐ x ∂μ, Integrable (fun v => u (x,v)) ξ)
    (work : Integrable (fun x => E x * ∫ v, u (x,v) ∂ξ) μ)
    (mf : ∀ n, Measurable (f n))
    (bd : ∀ n, ∀ᵐ z ∂μ.prod ξ, |f n z| ≤ E z.1 * u z)
    (lim : ∀ᵐ z ∂μ.prod ξ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∫ z, f n z ∂μ.prod ξ) atTop (𝓝 (∫ z, g z ∂μ.prod ξ)) := by
  have iw : Integrable (fun z => E z.1 * u z) (μ.prod ξ) := by
    refine (integrable_prod_iff (by fun_prop)).mpr ⟨iu.mono fun x h => h.const_mul (E x), ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pe _) (pu _)), integral_const_mul]
      using work
  exact tendsto_integral_of_dominated_convergence _ (fun n => (mf n).aestronglyMeasurable)
    iw (fun n => by simpa only [Real.norm_eq_abs] using bd n) lim

end PlasmaLean.Circular.Construction.Flow.Persist.Reaction

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverseCircle

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- The weighted essential supremum A, the M24 bounds, and the spherical
form of M25. The physical time slices use the lifted normal line. -/
structure Reduction (T K L : ℝ) (a d h : Box) (e : ℕ → Box) (A b : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  length : T ≤ K
  big : 1 ≤ K
  base : 1 ≤ L
  size : L*exp T*(2*L^2) ≤ K
  weight : (∫ x, beta x) ≤ L
  box : (∫ x, beta x)*d.bound ≤ L
  ib : IntegrableOn b (Icc 0 T)
  ia : IntegrableOn A (Icc 0 T)
  ig : IntegrableOn (fun s => b s*A s) (Icc 0 T)
  idm : IntegrableOn d.mass (Icc 0 T)
  ie : ∀ n, IntegrableOn (e n).mass (Icc 0 T)
  positive : ∀ᵐ s ∂volume.restrict (Icc 0 T), 1 ≤ b s ∧ 0 ≤ A s
  ordinary : ∀ᵐ s ∂volume.restrict (Icc 0 T), d.mass s ≤ K*accum (fun x => b x*A x) s
  singular : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T),
    (e n).mass s ≤ K*scale n*accum (fun x => b x*A x) s
  profile : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    Integrable (a.column s) ∧ Integrable (d.column s) ∧ Integrable (h.column s) ∧
    (∀ᵐ z, a.column s z ≤ A s) ∧ (∀ M, (∀ᵐ z, a.column s z ≤ M) → A s ≤ M)
  cut : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T), Integrable ((e n).column s) ∧
    ∀ᵐ z : ℝ, ∀ᵐ x, h.val s z x ≤ L*(e n).val s z x + L*cutoff n
  field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
    a.val t z x ≤ L * retarded (packet d a h t) t z x

namespace Reduction
variable {T K L : ℝ} {a d h : Box} {e : ℕ → Box} {A b : ℝ → ℝ}
    (r : Reduction T K L a d h e A b)
include r

private theorem kernel (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntegrableOn (integrand A d.mass (e n).mass n t) (Ioo 0 t) := by
  have sub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have m : IntegrableOn (fun s => min 1 (d.mass s/(t-s))) (Ioo 0 t) := by
    have i : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioo 0 t)) := integrable_const _
    refine i.mono' (aemeasurable_const.min
      ((r.idm.mono_set sub).aemeasurable.div
        (show Continuous (fun s : ℝ => t-s) by fun_prop).aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have pos : 0 ≤ d.mass s := integral_nonneg (d.col_pos s)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (div_nonneg pos (sub_nonneg.mpr hs.2.le)))]
    exact min_le_left _ _
  have j : IntegrableOn (fun s => A s + cutoff n) (Icc 0 t) :=
    (r.ia.mono_set (Icc_subset_Icc_right ht.2)).add (integrable_const _)
  have f : ContinuousOn (fun s => t-s) (Icc 0 t) := by fun_prop
  exact ((m.add (r.idm.mono_set sub)).add ((r.ie n).mono_set sub)).add
    ((j.continuousOn_mul f isCompact_Icc).mono_set Ioo_subset_Icc_self)

theorem column_at {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (z : ℝ)
    (field : ∀ᵐ x, a.val t z x ≤ L * retarded (packet d a h t) t z x) :
    a.column t z ≤ K*(∫ s in (0:ℝ)..t, integrand A d.mass (e n).mass n t s) := by
  let f := packet d a h t
  have pl := zero_lt_one.trans_le r.base
  have mz : Measurable (slice t z) := by unfold slice; fun_prop
  obtain ⟨i,u⟩ := tangential_Fubini f mz (shift_meas t) (shift_le ht.2)
  obtain ⟨j,v⟩ := sphere f t z
  rw [v] at u
  have bound : a.column t z ≤ L * (∫ x, beta x * retarded f t z x) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (a.integ t z) (i.const_mul L)
    filter_upwards [field] with x hx
    refine (mul_le_mul_of_nonneg_left hx (show 0 ≤ beta x from (exp_pos _).le)).trans_eq ?_
    change beta x * (L * retarded f t z x) = L * (beta x * retarded f t z x)
    ring
  refine (bound.trans (mul_le_mul_of_nonneg_left u pl.le)).trans ?_
  let G := integrand A d.mass (e n).mass n t
  have sub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have m : (∫ s in Ioo 0 t, circle f t z s) ≤ 2*L^2*(∫ s in Ioo 0 t, G s) := by
    rw [← integral_const_mul]
    apply integral_mono_ae j ((r.kernel n t ht).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae_restrict_of_subset sub r.profile,
      ae_restrict_of_ae_restrict_of_subset sub (r.cut n),
      ae_restrict_of_ae_restrict_of_subset sub r.positive] with s hs p c pos
    exact circle_cost r.base r.weight r.box n hs z p.2.1 p.1 p.2.2.1 c.1 pos.2 p.2.2.2.1 c.2
  have gg : 0 ≤ ∫ s in Ioo 0 t, G s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset sub r.positive] with s hs p
    have dm : 0 ≤ d.mass s := integral_nonneg (d.col_pos s)
    have em : 0 ≤ (e n).mass s := integral_nonneg ((e n).col_pos s)
    have pos := p.2
    have q := sub_pos.mpr hs.2
    have c := cutoff_pos n
    unfold G integrand
    positivity
  rw [intervalIntegral.integral_of_le ht.1,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ L*exp T)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r.size gg)

end Reduction

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeOsgood

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

theorem cap_kernel {r d ε : ℝ} (pr : 0 ≤ r) (pd : 0 ≤ d) (pe : 0 < ε) :
    min 1 (d/r) ≤ (d+ε)*(r+ε)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add]
  apply add_le_add _ (mul_le_of_le_one_left pe.le (min_le_left _ _))
  rcases pr.eq_or_lt with h|h
  · rwa [← h,mul_zero]
  exact (le_div_iff₀ h).mp (min_le_right _ _)

theorem radial {K t : ℝ} (hk : 1 ≤ K) (pt : 0 ≤ t) (ht : t ≤ K) (n : ℕ) :
    IntervalIntegrable (fun s => (t-s+cutoff n)⁻¹) volume 0 t ∧
    (∫ s in (0:ℝ)..t, (t-s+cutoff n)⁻¹) ≤ 2*K*scale n := by
  have pos (s : ℝ) (hs : s ∈ uIcc 0 t) : 0 < t-s+cutoff n := by
    rw [uIcc_of_le pt] at hs
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (cutoff_pos n)
  have i : IntervalIntegrable (fun s => (t-s+cutoff n)⁻¹) volume 0 t :=
    (show ContinuousOn (fun s => (t-s+cutoff n)⁻¹) (uIcc 0 t) from
      ContinuousOn.inv₀ (by fun_prop) (fun s h => (pos s h).ne')).intervalIntegrable
  have d (s) (h : s ∈ uIcc 0 t) :
      HasDerivAt (fun y => -log (t-y+cutoff n)) ((t-s+cutoff n)⁻¹) s := by
    have a := ((hasDerivAt_id' s).const_sub t).add_const (cutoff n)
    simpa [Function.comp_def,Pi.neg_def] using ((hasDerivAt_log (pos s h).ne').comp s a).neg
  refine ⟨i,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i,sub_self,zero_add,sub_zero,log_cutoff]
  have h := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos pt (cutoff_pos n))
  nlinarith [scale_le n,cutoff_le n]

def integrand (A D E : ℝ → ℝ) (n : ℕ) (t s : ℝ) :=
  min 1 (D s/(t-s)) + D s + E s + (t-s)*(A s+cutoff n)

variable {A D E g : ℝ → ℝ} {T K : ℝ}

private theorem major {a d e u r y : ℝ} (hk : 1 ≤ K) (n : ℕ)
    (pa : 0 ≤ a) (ag : a ≤ u) (pd : 0 ≤ d) (py : 0 ≤ y)
    (hd : d ≤ K*y) (he : e ≤ K*scale n*y) (pr : 0 ≤ r) (hr : r ≤ K) :
    min 1 (d/r) + d + e + r*(a+cutoff n) ≤
      K*(y+cutoff n)*(r+cutoff n)⁻¹ + 3*(K*scale n*(y+cutoff n)) + K*u := by
  have k : 0 ≤ K := by linarith
  have p := cutoff_pos n
  have l := scale_le n
  have i : d+cutoff n ≤ K*(y+cutoff n) := by nlinarith
  have j := (cap_kernel pr pd p).trans
    (mul_le_mul_of_nonneg_right i (inv_nonneg.mpr (by positivity)))
  have m := mul_le_mul_of_nonneg_right hr (add_nonneg pa p.le)
  have v := mul_le_mul_of_nonneg_left l (show 0 ≤ K*(y+cutoff n) by positivity)
  have w := mul_le_mul_of_nonneg_left ag k
  have a' : 0 ≤ K*scale n*cutoff n := mul_nonneg (by nlinarith) p.le
  nlinarith [mul_nonneg k py,mul_nonneg k p.le]

theorem interval_cost (hk : 1 ≤ K) (hT : T ≤ K) (ig : IntegrableOn g (Icc 0 T))
    (n : ℕ) (a : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ A s ∧ A s ≤ g s)
    (d : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ D s ∧ D s ≤ K*accum g s)
    (e : ∀ᵐ s ∂volume.restrict (Icc 0 T), E s ≤ K*scale n*accum g s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : IntervalIntegrable (integrand A D E n t) volume 0 t) :
    (∫ s in (0:ℝ)..t, integrand A D E n t s) ≤
      6*K*(K*scale n*(accum g t + cutoff n)) := by
  have pg := a.mono fun _ h => h.1.trans h.2
  have mono := accum_mono ig pg
  have k := zero_lt_one.trans_le hk
  have py : 0 ≤ accum g t := by
    simpa [accum] using mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have p := cutoff_pos n
  have l := scale_pos n
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let Z := K*(accum g t + cutoff n)
  let B := K*scale n*(accum g t + cutoff n)
  obtain ⟨ir,bd⟩ := radial hk ht.1 (ht.2.trans hT) n
  have gi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (ig.mono_set sub)
  have cm : IntervalIntegrable (fun _ => 3*B) volume 0 t := intervalIntegrable_const
  have rhs := ((ir.const_mul Z).add cm).add (gi.const_mul K)
  refine (intervalIntegral.integral_mono_ae_restrict ht.1 i rhs ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae_restrict_of_subset sub a,
      ae_restrict_of_ae_restrict_of_subset sub d,ae_restrict_of_ae_restrict_of_subset sub e]
        with s hs ha hd he
    have le := mono (sub hs) ht hs.2
    exact major hk n ha.1 ha.2 hd.1 py (hd.2.trans (mul_le_mul_of_nonneg_left le k.le))
      (he.trans (mul_le_mul_of_nonneg_left le (by positivity)))
      (sub_nonneg.mpr hs.2) (by linarith [hs.1,ht.2])
  rw [intervalIntegral.integral_add ((ir.const_mul Z).add cm) (gi.const_mul K)]
  rw [intervalIntegral.integral_add (ir.const_mul Z) cm,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
  have zb : 0 ≤ Z := by unfold Z; positivity
  have gb : accum g t ≤ B :=
    (le_add_of_nonneg_right p.le).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hk (scale_le n)))
  have pos : 0 ≤ B := py.trans gb
  have q : Z*(2*K*scale n) = 2*K*B := by unfold Z B; ring
  have q' := mul_le_mul_of_nonneg_left bd zb
  rw [q] at q'
  change _ + _ + K*accum g t ≤ 6*K*B
  nlinarith [mul_le_mul_of_nonneg_left gb k.le,mul_le_mul_of_nonneg_right (ht.2.trans hT) pos]

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

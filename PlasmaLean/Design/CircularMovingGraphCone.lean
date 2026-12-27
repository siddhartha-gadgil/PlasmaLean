/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeComparison

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {K T : ℝ} {A D b : ℝ → ℝ} {E : ℕ → ℝ → ℝ}

/-- The absolute field discrepancy, phase discrepancy and every singular
discrepancy vanish on a common full-measure set of times. -/
theorem Comparison.vanish (h : Comparison T K A D b E) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), A t = 0 ∧ D t = 0 ∧ ∀ n, E n t = 0 := by
  have pg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ b s*A s :=
    h.positive.mono fun _ hs => mul_nonneg (zero_le_one.trans hs.1) hs.2
  have zero := h.zero T (right_mem_Icc.mpr h.time)
  rw [accum,intervalIntegral.integral_of_le h.time,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at zero
  have az := (integral_eq_zero_iff_of_nonneg_ae pg h.ig).mp zero
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.positive,h.ordinary,az,
    ae_all_iff.mpr h.singular] with t ht p d a e
  have z := h.zero t ht
  rw [z,mul_zero] at d
  refine ⟨(mul_eq_zero.mp (show b t*A t = 0 from a)).resolve_left
    (zero_lt_one.trans_le p.1).ne',le_antisymm d.2 d.1,?_⟩
  intro n
  have q := e n
  rw [z,mul_zero] at q
  exact le_antisymm q.2 q.1

/-- Consequence for a nonnegative singular column cost approximated at
every dyadic cutoff, without a priori integrability in time. -/
theorem Comparison.singular_vanish (h : Comparison T K A D b E)
    {F : ℝ → ℝ} {C : ℝ}
    (cut : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ F t ∧ F t ≤ C*(E n t + cutoff n)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), F t = 0 := by
  have lim : Tendsto cutoff atTop (𝓝 0) := by
    unfold cutoff
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  filter_upwards [h.vanish,ae_all_iff.mpr cut] with t ht m
  refine le_antisymm ?_ (m 0).1
  have a : Tendsto (fun n => C*cutoff n) atTop (𝓝 0) := by simpa using lim.const_mul C
  exact ge_of_tendsto' a fun n => by simpa only [ht.2.2 n,zero_add] using (m n).2

/-- After polar integration, the singular moment is ∫f dr. A corrected
regularized moment e includes a factor at least 3/4 of r²/(ε²+r²).
The cap P is arbitrary and the near-origin cost is independent of it. -/
theorem singular_cut {f e : ℝ → ℝ} {P ε M : ℝ} (p : 0 < ε)
    (q : ε ≤ P) (i : IntegrableOn f (Icc 0 P)) (j : IntegrableOn e (Icc 0 P))
    (box : ∀ᵐ r ∂volume.restrict (Icc 0 P), 0 ≤ f r ∧ f r ≤ M)
    (cost : ∀ᵐ r ∂volume.restrict (Icc 0 P),
      (3/4)*(r^2/(ε^2+r^2))*f r ≤ e r) :
    (∫ r in (0:ℝ)..P, f r) ≤ (8/3)*(∫ r in (0:ℝ)..P, e r) + M*ε := by
  have a : Icc 0 ε ⊆ Icc 0 P := Icc_subset_Icc_right q
  have s : Icc ε P ⊆ Icc 0 P := Icc_subset_Icc_left p.le
  have ia := (intervalIntegrable_iff_integrableOn_Icc_of_le p.le).mpr (i.mono_set a)
  have is := (intervalIntegrable_iff_integrableOn_Icc_of_le q).mpr (i.mono_set s)
  have js := (intervalIntegrable_iff_integrableOn_Icc_of_le q).mpr (j.mono_set s)
  have small : (∫ r in (0:ℝ)..ε, f r) ≤ M*ε := by
    have l := intervalIntegral.integral_mono_ae_restrict p.le ia
      (intervalIntegrable_const (c := M)) (ae_restrict_of_ae_restrict_of_subset a
        (box.mono fun _ h => h.2))
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm] at l
    exact l
  have big : (∫ r in ε..P, f r) ≤ ∫ r in ε..P, (8/3:ℝ)*e r := by
    apply intervalIntegral.integral_mono_ae_restrict q is (js.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset s box,ae_restrict_of_ae_restrict_of_subset s cost]
        with r hr b c
    have h : 1/2 ≤ r^2/(ε^2+r^2) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [hr.1])
    change f r ≤ 8/3*e r
    nlinarith [mul_le_mul_of_nonneg_right h b.1]
  have je : ∀ᵐ r ∂volume.restrict (Icc 0 P), 0 ≤ e r := by
    filter_upwards [box,cost] with r b c
    exact (mul_nonneg (by positivity) b.1).trans c
  have le := intervalIntegral.integral_mono_interval p.le q le_rfl
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self je)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (p.le.trans q)).mpr j)
  rw [← intervalIntegral.integral_add_adjacent_intervals ia is]
  rw [intervalIntegral.integral_const_mul] at big
  linarith

/-- The radial phase-box integral for the gradient of the singular test
costs only one logarithm. -/
theorem gradient_cost {P K : ℝ} (hk : 1 ≤ K) (pp : 0 ≤ P) (hP : P ≤ K) (n : ℕ) :
    (∫ r in (0:ℝ)..P, r^3/(cutoff n ^ 2+r^2)^2) ≤ 4*K*scale n := by
  have p := cutoff_pos n
  have c : Continuous (fun r : ℝ => r^3/(cutoff n ^ 2+r^2)^2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun r => by positivity)
  have d := radial hk pp hP n
  have rev := intervalIntegral.integral_comp_sub_left (a := 0) (b := P)
    (fun r => r^3/(cutoff n ^ 2+r^2)^2) P
  rw [sub_self,sub_zero] at rev
  rw [← rev]
  have a : Continuous (fun r => (P-r)^3/(cutoff n ^ 2+(P-r)^2)^2) :=
    c.comp (continuous_const.sub continuous_id)
  refine (intervalIntegral.integral_mono_on pp (a.intervalIntegrable _ _)
    (d.1.const_mul (2:ℝ)) ?_).trans ?_
  · intro s hs
    have r := sub_nonneg.mpr hs.2
    let x := P-s
    change x^3/(cutoff n ^ 2+x^2)^2 ≤ 2*(x+cutoff n)⁻¹
    change 0 ≤ x at r
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x-cutoff n)),
      sq_nonneg (x*cutoff n),sq_nonneg (x^2),sq_nonneg (cutoff n^2)]
  rw [intervalIntegral.integral_const_mul]
  linarith [d.2]

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

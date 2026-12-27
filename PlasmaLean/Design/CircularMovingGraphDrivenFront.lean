/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenGrowth

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

def stripe (γ z : ℝ) := Ioo (z-γ) (z+γ)

theorem strip {γ M : ℝ} (pg : 0 ≤ γ) (pm : 0 ≤ M) (z : ℝ) (D : Set ℝ) :
    (∫ u in D, (stripe γ z).indicator (fun _ => M) u) ≤ 2*γ*M := by
  have i : IntegrableOn (fun _ => M) (stripe γ z) := integrableOn_const measure_Ioo_lt_top.ne
  refine (setIntegral_le_integral (i.integrable_indicator measurableSet_Ioo)
    (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => pm) _)).trans ?_
  rw [stripe,integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo_of_le (by linarith)]
  exact le_of_eq (by ring)

theorem front {T t γ M ε : ℝ} (z : ℝ) (pg : 0 ≤ γ) (pm : 0 ≤ M) (pe : 0 ≤ ε)
    (pt : 0 ≤ t) (ht : t ≤ T) (g : ℝ → ℝ → ℝ)
    (p : ∀ s u, 0 ≤ g s u) (b : ∀ s u, g s u ≤ M)
    (away : ∀ s ∈ Ioo 0 t, ∀ u ∈ stripe (t-s) z, γ ≤ s →
      γ ≤ |u-s| → γ ≤ |u+s| → g s u ≤ ε) :
    (∫ s in Ioo 0 t, ∫ u in stripe (t-s) z, g s u) ≤
      2*T*M*γ + (2*T*ε + 4*γ*M)*T := by
  let B := 2*T*M
  let L := 2*T*ε + 4*γ*M
  have tp := pt.trans ht
  have bp : 0 ≤ B := by unfold B; positivity
  have lp : 0 ≤ L := by unfold L; positivity
  have i : IntegrableOn (fun _ => B) (Ioo (0:ℝ) γ) := integrableOn_const measure_Ioo_lt_top.ne
  have j := (i.integrable_indicator measurableSet_Ioo).integrableOn (s := Ioo (0:ℝ) t)
  have k : IntegrableOn (fun _ => L) (Ioo (0:ℝ) t) := integrableOn_const measure_Ioo_lt_top.ne
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun s => integral_nonneg (p s))
    (j.add k) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let D := stripe (t-s) z
    have w (a : ℝ) : (∫ _ in D, a) = 2*(t-s)*a := by
      rw [setIntegral_const,smul_eq_mul]
      unfold D stripe
      rw [Real.volume_real_Ioo_of_le (by linarith [hs.2])]
      ring
    by_cases h : s < γ
    · have u : s ∈ Ioo (0:ℝ) γ := ⟨hs.1,h⟩
      simp only [Pi.add_apply,indicator_of_mem u]
      have m : IntegrableOn (fun _ => M) D := integrableOn_const measure_Ioo_lt_top.ne
      refine (integral_mono_of_nonneg (ae_of_all _ (p s)) m (ae_of_all _ (b s))).trans ?_
      rw [w]
      exact (mul_le_mul_of_nonneg_right (by linarith [hs.1] : 2*(t-s) ≤ 2*T) pm).trans
        (le_add_of_nonneg_right lp)
    have I (a) : IntegrableOn ((stripe γ a).indicator (fun _ => M)) D :=
      ((show IntegrableOn (fun _ => M) (stripe γ a) from
        integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo).integrableOn
    have e : IntegrableOn (fun _ => ε) D := integrableOn_const measure_Ioo_lt_top.ne
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ (p s)) (e.add ((I s).add (I (-s)))) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp only [Pi.add_apply,indicator,stripe,mem_Ioo]
      split_ifs with a c d
      · linarith [b s u]
      · linarith [b s u]
      · linarith [b s u]
      have outside (v : ℝ) (hv : ¬(v-γ < u ∧ u < v+γ)) : γ ≤ |u-v| := by
        by_contra! bad
        exact hv (by constructor <;> linarith [(abs_lt.mp bad).1,(abs_lt.mp bad).2])
      simpa using away s hs u hu (not_lt.mp h) (outside s a) (by simpa using outside (-s) d)
    rw [integral_add' e ((I s).add (I (-s))),integral_add' (I s) (I (-s)),w]
    exact le_trans (by unfold L; linarith [strip pg pm s D,strip pg pm (-s) D,
      mul_le_mul_of_nonneg_right ((sub_le_self t hs.1.le).trans ht) pe] : _ ≤ L)
      (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => bp) _))
  rw [integral_add' j k,setIntegral_const,Real.volume_real_Ioo_of_le pt,smul_eq_mul]
  have m := setIntegral_le_integral (s := Ioo (0:ℝ) t) (i.integrable_indicator measurableSet_Ioo)
    (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => bp) _)
  nth_rw 2 [integral_indicator measurableSet_Ioo] at m
  rw [setIntegral_const,Real.volume_real_Ioo_of_le pg,
    smul_eq_mul] at m
  change _ ≤ B*γ + L*T
  nlinarith

end PlasmaLean.Circular.Construction.Flow.Persist.Driven

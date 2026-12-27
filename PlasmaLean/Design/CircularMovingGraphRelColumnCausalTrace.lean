/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalSplit

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

variable {T x κ t : ℝ} {f D : ℝ → ℝ}

theorem constant (T : ℝ) (h : 0 ≤ T) (x : ℝ) : Trace T x (fun _ => x) 0 := by
  refine ⟨h,integrable_zero _ _ _,⟨0,le_rfl,by simp⟩,?_⟩
  filter_upwards with t
  simp [representative,prefixIntegral]

theorem centered (j : Trace T x f D) {ψ : ℝ → ℝ} (c : ContDiff ℝ ∞ ψ) (e : ψ T = 0) :
    (∫ s in Ioc 0 T, (f s-x) * -deriv ψ s) = ∫ s in Ioc 0 T, D s * ψ s := by
  have m := ((constant T j.time x).test j (c.of_le (by simp)) e contDiff_id
    (fun t => hasDerivAt_id' t) 1).2
  have i : IntegrableOn (fun s => f s-x) (Ioc 0 T) :=
    (input j).sub (integrableOn_const measure_Ioc_lt_top.ne)
  have g : IntegrableOn (fun s => deriv ψ s * (f s-x)) (Ioc 0 T) := by
    rw [MeasureTheory.IntegrableOn,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [MeasureTheory.IntegrableOn,Measure.restrict_congr_set Ioc_ae_eq_Icc] at i
    exact IntegrableOn.continuousOn_mul (c.continuous_deriv (by simp)).continuousOn i isCompact_Icc
  have k : IntegrableOn (fun s => ψ s * D s) (Ioc 0 T) := by
    have w := j.rate
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at w ⊢
    exact w.continuousOn_mul c.continuous.continuousOn isCompact_Icc
  simp only [div_one,Pi.zero_apply,sub_zero,one_mul,id_eq,sub_self,mul_zero,neg_zero] at m
  rw [integral_add g k] at m
  simp_rw [mul_neg,mul_comm _ (deriv ψ _),mul_comm (D _) (ψ _)]
  rw [integral_neg]
  exact (neg_eq_of_add_eq_zero_right m)

theorem derivative (j : Trace T x f D) (p : 0 < κ) (ht : t ≤ T) :
    deriv (smooth T x f κ) t = smooth T 0 D κ t := by
  have i : IntegrableOn (fun s => f s-x) (Ioc 0 T) :=
    (input j).sub (integrableOn_const measure_Ioc_lt_top.ne)
  rw [deriv_split (input j) p x ht,deriv_smooth i p,smooth,extend_zero,extend_zero]
  have aux (f g : ℝ → ℝ) : (fun s => (Ioc 0 T).indicator f s * g s) = (Ioc 0 T).indicator (fun s => f s * g s) := by ext s; by_cases a : s ∈ Ioc 0 T <;> simp [a]
  rw [aux _ (fun s => deriv (bump κ) (t-κ-s)),aux _ (atCenter κ (t-κ))]
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  have e : atCenter κ (t-κ) T = 0 :=
    bump_off p (show κ ≤ ‖t-κ-T‖ by rw [Real.norm_eq_abs];linarith [neg_le_abs (t-κ-T)])
  simpa only [center_deriv,neg_neg] using centered j (center_smooth κ (t-κ)) e

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal

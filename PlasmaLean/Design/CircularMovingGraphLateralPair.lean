/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralShear

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {A : Space → ℝ} {ψ : ℝ → ℝ}

theorem Inputs.pair (r : Inputs x T v U F A G) (hv : v < 1)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) :
    (∫ t, ψ t*((1-v)*side x T U t)) ≤ budget x T A G * (∫ t, ψ t) := by
  obtain ⟨M,hM⟩ := k.exists_bound_of_continuous c
  have j : Integrable (fun q => ψ q.2*((1-v)*sheet x T U q)) :=
    ((sheet_integrable r.mass).const_mul _).bdd_mul
      (c.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun q => hM _)
  refine le_trans (le_of_eq ?_) (r.limit hv c k p z)
  unfold side
  simp_rw [← integral_const_mul]
  rw [← integral_prod_symm _ j]
  unfold cylinder
  rw [Measure.prod_restrict,← integral_indicator
    (measurableSet_closedBall.prod measurableSet_Ioc)]
  refine Eq.trans ?_ ((shear_preserve x).integral_comp' _)
  apply integral_congr_ae
  filter_upwards with q
  unfold sheet
  by_cases h : shear x q ∈ closedBall x T ×ˢ Ioc 0 T
  · simp only [indicator_of_mem h]
    change ψ q.2 * _ = _ * ψ (q.2-‖q.1-x‖+‖q.1-x‖)
    rw [sub_add_cancel,mul_comm]
  simp [indicator_of_notMem h]

theorem budget_nonneg (x T A G) : 0 ≤ budget x T A G :=
  add_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (integral_nonneg (fun _ => abs_nonneg _))

theorem side_nonneg (p : ∀ q, 0 ≤ U q) (x T t) : 0 ≤ side x T U t :=
  integral_nonneg fun _ => indicator_nonneg (fun q _ => p q) _

theorem Inputs.local (r : Inputs x T v U F A G) (hv : v < 1)
    {χ : ℝ → ℝ} (c : Continuous χ) (p : ∀ s, χ s ∈ Icc 0 1) (z : ∀ s, T ≤ s → χ s = 0) :
    ∀ᵐ t, χ t*((1-v)*side x T U t) ≤ budget x T A G := by
  have i : Integrable (side x T U) :=
    Integrable.integral_prod_right (μ := volume) (ν := volume) (sheet_integrable r.mass)
  have l := ((i.const_mul (1-v)).bdd_mul c.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (p t).1]; exact (p t).2))
  suffices ∀ᵐ t, |χ t*((1-v)*side x T U t)| ≤ budget x T A G from
    this.mono fun t h => (le_abs_self _).trans h
  apply Planar.ae_of_pair l.locallyIntegrable
  intro ψ d k pos
  have w := r.pair hv (d.continuous.mul c) k.mul_right (fun t => mul_nonneg (pos t) (p t).1)
    (fun t ht => by simp [z t ht])
  simp only [Pi.mul_apply,mul_assoc] at w
  rw [abs_of_nonneg (integral_nonneg (fun t => mul_nonneg (pos _)
    (mul_nonneg (p t).1 (mul_nonneg (sub_nonneg.mpr hv.le) (side_nonneg r.pos _ _ _)))))]
  refine w.trans (mul_le_mul_of_nonneg_left ?_ (budget_nonneg _ _ _ _))
  exact integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (pos t) (p t).1)
    (d.continuous.integrable_of_hasCompactSupport k)
    (ae_of_all _ fun t => mul_le_of_le_one_right (pos t) (p t).2)

/-- Uniform bound on unweighted lateral cone discrepancy at almost
every vertex time, without a trace assumption along individual rays. -/
theorem Inputs.lateral (r : Inputs x T v U F A G) (hv : v < 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (1-v)*
      (∫ y in ball x t, U (y,t-‖y-x‖)) ≤ budget x T A G := by
  let χ (n : ℕ) (s : ℝ) := min 1 (max 0 (n*(T-s)))
  have e (n) := r.local hv (χ := χ n) (by unfold χ; fun_prop)
    (fun s => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩)
    (fun s hs => by
      have h : (n:ℝ)*(T-s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hs)
      unfold χ
      rw [max_eq_left h,min_eq_right zero_le_one])
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr e),ae_restrict_mem measurableSet_Ioo] with t h ht
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(T-t))
  have k : 1 ≤ (n:ℝ)*(T-t) := ((div_lt_iff₀ (sub_pos.mpr ht.2)).mp hn).le
  have b := h n
  unfold χ at b
  rw [min_eq_left (le_max_of_le_right k),one_mul,side_eq ht.2.le] at b
  exact b

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral

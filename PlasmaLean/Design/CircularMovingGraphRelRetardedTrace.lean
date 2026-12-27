/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceCost

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v δ h : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {ψ : ℝ → ℝ}

variable {D : ℝ → ℝ} {C B : ℝ}

theorem thinCost_nonneg (ph : 0 < h) (pv : 0 ≤ v) (pc : 0 ≤ C) (pb : 0 ≤ B)
    (pn : ∀ᵐ t, 0 ≤ D t) : 0 ≤ thinCost v h B C D := by
  have a := integral_nonneg_of_ae pn
  unfold thinCost
  positivity

theorem Inputs.thin_local (r : Inputs x T v U F 0 G) (hv : v < 1)
    (ph : 0 < h) (pv : 0 ≤ v) (pc : 0 ≤ C) (pb : 0 ≤ B)
    (di : Integrable D) (pn : ∀ᵐ t, 0 ≤ D t)
    (ap : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T U t ≤ D t + C)
    (b : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T (fun q => |G q|) t ≤ B)
    {χ : ℝ → ℝ} (c : Continuous χ) (p : ∀ s, χ s ∈ Icc 0 1) (z : ∀ s, T ≤ s → χ s = 0) :
    ∀ᵐ t, χ t*((1-v)*side x T U t) ≤ thinCost v h B C D := by
  have i : Integrable (side x T U) :=
    Integrable.integral_prod_right (μ := volume) (ν := volume) (sheet_integrable r.mass)
  have l := ((i.const_mul (1-v)).bdd_mul c.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (p t).1]; exact (p t).2))
  suffices ∀ᵐ t, |χ t*((1-v)*side x T U t)| ≤ thinCost v h B C D from
    this.mono fun t h => (le_abs_self _).trans h
  apply Planar.ae_of_pair l.locallyIntegrable
  intro ψ d k pos
  have w := r.thin_bound ph pv pc pb di pn ap b (d.continuous.mul c) k.mul_right (fun t => mul_nonneg (pos t) (p t).1)
    (fun t ht => by simp [z t ht])
  simp only [Pi.mul_apply,mul_assoc] at w
  rw [abs_of_nonneg (integral_nonneg (fun t => mul_nonneg (pos _)
    (mul_nonneg (p t).1 (mul_nonneg (sub_nonneg.mpr hv.le) (side_nonneg r.pos _ _ _)))))]
  refine w.trans (mul_le_mul_of_nonneg_left ?_ (thinCost_nonneg ph pv pc pb pn))
  exact integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (pos t) (p t).1)
    (d.continuous.integrable_of_hasCompactSupport k)
    (ae_of_all _ fun t => mul_le_of_le_one_right (pos t) (p t).2)

/-- Thin slab bound on unweighted lateral cone discrepancy at almost
every vertex time, without a trace assumption along individual rays. -/
theorem Inputs.thin (r : Inputs x T v U F 0 G) (hv : v < 1)
    (ph : 0 < h) (pv : 0 ≤ v) (pc : 0 ≤ C) (pb : 0 ≤ B)
    (di : Integrable D) (pn : ∀ᵐ t, 0 ≤ D t)
    (ap : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T U t ≤ D t + C)
    (b : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T (fun q => |G q|) t ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (1-v)*
      (∫ y in ball x t, U (y,t-‖y-x‖)) ≤ thinCost v h B C D := by
  let χ (n : ℕ) (s : ℝ) := min 1 (max 0 (n*(T-s)))
  have e (n) := r.thin_local hv ph pv pc pb di pn ap b (χ := χ n) (by unfold χ; fun_prop)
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

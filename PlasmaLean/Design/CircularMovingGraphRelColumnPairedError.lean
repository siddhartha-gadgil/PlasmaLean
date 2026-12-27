/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyPath
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPoint
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTime

/-! # Paired commutator errors at fixed positive separation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction Planar

variable {T η : ℝ} {S : Set Y} {W : ℝ → Y × Y → ℝ}

/-- A one-point majorant transfers to pairs with cost twice the volume. -/
theorem paired_majorant {F : ℝ → Y → ℝ} {G : ℝ → Y × Y → ℝ}
    (k : IsCompact S) (h : Confined T F) (A : ℝ)
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, G t x = 0)
    (le : ∀ t ∈ Icc 0 T, ∀ x ∈ S ×ˢ S, ‖G t x‖ ≤ A * (F t x.1 + F t x.2)) :
    ‖∫ t in Ioc 0 T, ∫ x, G t x‖ ≤
      A * (2 * volume.real S) * (∫ t in Ioc 0 T, ∫ x in S, F t x) := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((h.time_integral k).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have a := Ioc_subset_Icc_self ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (off _ a)]
  let μ := (volume : Measure Y).restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  have l := (h.restricted k a).comp_fst μ
  have r := (h.restricted k a).comp_snd μ
  rw [Measure.volume_eq_prod Y Y, ← Measure.prod_restrict]
  refine (norm_integral_le_of_norm_le ((l.add r).const_mul A) ?_).trans_eq ?_
  · rw [Measure.prod_restrict]
    exact (ae_restrict_mem (k.prod k).measurableSet).mono (le t a)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add l r, integral_prod _ l, integral_prod _ r]
  simp only [μ, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, integral_const_mul]
  ring

/-- Absolute differences vanish at fixed separation for any locally
bounded measurable family converging in space-time L¹. -/
theorem paired_abs_limit {F : ℕ → ℝ → Y → ℝ} (k : IsCompact S)
    (w : Confined T W) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0)
    (p : 0 < η) (h : ∀ n, Confined T (F n))
    (lim : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in S, |F n t x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x, W t x * |increment η (F n t) x|)
      atTop (𝓝 0) := by
  obtain ⟨B,pb,b⟩ := w.bound (k.prod k)
  refine squeeze_zero_norm (a := fun n => B/η * (2 * volume.real S) *
    (∫ t in Ioc 0 T, ∫ x in S, |F n t x|)) (fun n => ?_) (by
      simpa only [mul_zero] using lim.const_mul (B/η * (2 * volume.real S)))
  apply paired_majorant k ((h n).through continuous_abs)
  · intro t ht x hx
    rw [off t ht x hx,zero_mul]
  intro t ht x hx
  rw [norm_mul,Real.norm_eq_abs |increment η (F n t) x|, abs_abs,increment, abs_div,abs_of_pos p]
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (b _ ht _ hx) ((abs_sub _ _).trans_eq (add_comm _ _)) (abs_nonneg _) pb) p.le

theorem paired_abs_integrable {F : ℝ → Y → ℝ} (k : IsCompact S)
    (w : Confined T W) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0)
    (η : ℝ) (h : Confined T F) :
    Integrable (fun z : ℝ × Y × Y => W z.1 z.2 * |increment η (F z.1) z.2|)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  (w.mul ((h.increment_pair η).through continuous_abs)).joint (k.prod k)
    (fun t ht x hx => by simp [off t ht x hx])

open Absorption

theorem paired_spin_integrable {C : ℝ → Fin 3 → Y → ℝ} (k : IsCompact S)
    (w : Confined T W) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0)
    (η : ℝ) (h : ∀ j, Confined T (fun t => C t j)) :
    Integrable (fun z : ℝ × Y × Y => spinResidual η (W z.1) (C z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  (w.mul (Confined.sum Finset.univ (fun j => ((h j).increment_pair η).pow 2))).joint
    (k.prod k) (fun t ht x hx => by simp [off t ht x hx])

theorem paired_spin_limit {C : ℕ → ℝ → Fin 3 → Y → ℝ} (k : IsCompact S)
    (w : Confined T W) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0)
    (p : 0 < η) (h : ∀ n j, Confined T (fun t => C n t j))
    (lim : ∀ j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in S, |C n t j x|^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x, spinResidual η (W t) (C n t) x)
      atTop (𝓝 0) := by
  obtain ⟨B,pb,b⟩ := w.bound (k.prod k)
  have c (n : ℕ) (j : Fin 3) : Confined T (fun t x => |C n t j x|^2) :=
    ((h n j).through continuous_abs).pow 2
  have g : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in S, ∑ j, |C n t j x|^2)
      atTop (𝓝 0) := by
    have d := tendsto_finsetSum Finset.univ (fun j _ => lim j)
    simp only [Finset.sum_const_zero] at d
    apply d.congr
    intro n
    have a (j : Fin 3) (_ : j ∈ Finset.univ) := (c n j).time_integral k
    rw [← integral_finsetSum _ a]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact (integral_finsetSum _ (fun j _ => (c n j).restricted k
      (Ioc_subset_Icc_self ht))).symm
  refine squeeze_zero_norm (a := fun n => 2*B/η^2 * (2 * volume.real S) *
    (∫ t in Ioc 0 T, ∫ x in S, ∑ j, |C n t j x|^2)) (fun n => ?_) (by
      simpa only [mul_zero] using g.const_mul (2*B/η^2 * (2 * volume.real S)))
  apply paired_majorant k (Confined.sum Finset.univ (c n))
  · intro t ht x hx
    simp [spinResidual,off t ht x hx]
  intro t ht x hx
  rw [spinResidual,norm_mul,Real.norm_eq_abs (∑ j, increment η (C n t j) x ^ 2),
    abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _),← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [increment,div_pow,← mul_div_assoc,div_mul_eq_mul_div,sq_abs,sq_abs]
  apply div_le_div_of_nonneg_right _ (pow_nonneg p.le 2)
  refine (mul_le_mul_of_nonneg_right (b _ ht _ hx) (sq_nonneg _)).trans ?_
  rw [mul_comm 2 B, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pb
  nlinarith [sq_nonneg (C n t j x.1 + C n t j x.2)]

namespace Energy.Regular

open Translate

variable {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {α : Fin 6 → ℝ} {b : ScalePath}

/-- Paired transport errors vanish along the same scales as the energy estimate. -/
theorem paired_drift (a : Regular r α S b) (i : Fin 6) (k : IsCompact S)
    (w : Continuous (Function.uncurry W))
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0) (p : 0 < η) :
    (∀ n, Integrable (fun z : ℝ × Y × Y => W z.1 z.2 *
      |increment η (driftError (speciesPhase r i z.1) (b.k n) (speciesFlow r i z.1)) z.2|)
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x, W t x *
      |increment η (driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t)) x|)
      atTop (𝓝 0) := by
  have h (n : ℕ) : Confined T (fun t =>
      driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t)) :=
    (confined_phase r i).drift (rectangle_smooth _ _)
      (rectangle_compact (mul_pos (b.window n).1 (b.positive n)) (b.positive n))
      (confined_flow r i)
  exact ⟨fun n => paired_abs_integrable k (.joint_cont w) off η (h n),
    paired_abs_limit k (.joint_cont w) off p h (a.drift i)⟩

/-- No new selection of scales is required for the squared angular error. -/
theorem paired_spin (a : Regular r α S b) (i : Fin 6) (k : IsCompact S)
    (w : Continuous (Function.uncurry W))
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0) (p : 0 < η) :
    (∀ n, Integrable (fun z : ℝ × Y × Y => spinResidual η (W z.1)
      (spinError (speciesPhase r i z.1) (b.k n) (softRate (α i) (b.δ n))) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x, spinResidual η (W t)
      (spinError (speciesPhase r i t) (b.k n) (softRate (α i) (b.δ n))) x)
      atTop (𝓝 0) := by
  let C := fun n t => spinError (speciesPhase r i t) (b.k n) (softRate (α i) (b.δ n))
  have h (n : ℕ) (j : Fin 3) : Confined T (fun t => C n t j) :=
    (confined_phase r i).spin (rectangle_smooth _ _)
      (rectangle_compact (mul_pos (b.window n).1 (b.positive n)) (b.positive n))
      (species_local r i) (softRate_bound (α i) (b.positive n))
      (softRate_smooth _ _).continuous j
  exact ⟨fun n => paired_spin_integrable (C:=C n) k (.joint_cont w) off η (h n),
    paired_spin_limit (C:=C) k (.joint_cont w) off p h (a.spin i)⟩

end Energy.Regular
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDipole

/-! # A uniform angular inverse for forces on the accelerated shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {δ κ : ℝ} {n : Fin 6 → ℝ → ℝ} {F : Phase → ℝ}

/-- The exact discrete inverse on the support of a dipole. -/
theorem inverse_point (h : ∀ i, Measurable (n i)) (d : Dipole F)
    (l : ∀ z, F z ≠ 0 → 0 < speed n δ z) (z : Phase) :
    let V := fun y => F y / speed n δ y
    ((∑ k, V ((multi h δ).phase k z))/6-V z)/δ = -F z := by
  rcases z with ⟨x,i,p⟩
  let θ := angularStep (n i ‖p‖) δ
  let z : Phase := (x,i,p)
  have e (k : Turn) : speed n δ ((multi h δ).phase k z) = speed n δ z := by
    change rate .dipole (n i ‖Bath.turn θ k p‖) δ = _
    rw [show ‖Bath.turn θ k p‖ = ‖p‖ from (turnLinear θ k).norm_map p]
    rfl
  have a : ∑ k, F ((multi h δ).phase k z) = 6*angularFactor θ * F z := d x i p θ
  intro V
  change ((∑ k, F ((multi h δ).phase k z) / speed n δ ((multi h δ).phase k z))/6-
    F z / speed n δ z)/δ = -F z
  simp_rw [e,← Finset.sum_div,a]
  calc
    _ = -(F z * (speed n δ z / speed n δ z)) := by
      conv_rhs => arg 1; rhs; lhs; change (1-angularFactor θ)/δ
      ring
    _ = _ := by
      by_cases f : F z = 0
      · simp [f]
      rw [div_self (l z f).ne',mul_one]

/-- The inverse in phase L², with no regularity of the spatial field required. -/
theorem inverse (h : ∀ i, Measurable (n i)) (d : Dipole F)
    (m : MemLp F 2 ν) (l : ∀ z, F z ≠ 0 → 1 ≤ κ^2 * speed n δ z) :
    ∃ v : Square, (multi h δ).generator 2 δ v = -m.toLp F ∧ ‖v‖ ≤ κ^2 * ‖m.toLp F‖ := by
  let V := fun z => F z / speed n δ z
  have a (z) (p : F z ≠ 0) : 0 < speed n δ z :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (l z p)) (sq_nonneg _)
  have b (z) : ‖V z‖ ≤ κ^2 * ‖F z‖ := by
    by_cases e : F z = 0
    · simp [V,e]
    unfold V
    rw [norm_div,Real.norm_of_nonneg (a z e).le,div_le_iff₀ (a z e)]
    nlinarith only [mul_le_mul_of_nonneg_right (l z e) (norm_nonneg (F z))]
  have i : MemLp V 2 ν := (m.norm.const_mul (κ^2)).mono'
    (m.aemeasurable.div (speed_measurable h δ).aemeasurable).aestronglyMeasurable
    (Eventually.of_forall b)
  refine ⟨i.toLp _,?_,?_⟩
  · apply Lp.ext
    filter_upwards [(multi h δ).generator_ae 2 δ (i.toLp V),i.coeFn_toLp,
      Lp.coeFn_neg (m.toLp F),m.coeFn_toLp,ae_all_iff.mpr fun j =>
        ((multi h δ).mp j).quasiMeasurePreserving.ae i.coeFn_toLp] with z c e q g t
    rw [c,e,q,Pi.neg_apply,g,Finset.sum_congr rfl (fun j _ => t j)]
    exact inverse_point h d a z
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [i.coeFn_toLp,m.coeFn_toLp] with z c e
    rw [c,e]
    exact b z

/-- Uniform absorption at every sufficiently small step. The threshold on
the angular rate only matters where the driving force is nonzero. -/
theorem absorb_dipoles (k : 0 < κ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {n : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (n i))
      {F : Phase → ℝ} (_ : Dipole F) (m : MemLp F 2 ν),
      (∀ z, F z ≠ 0 → (κ^2)⁻¹ ≤ n z.2.1 ‖z.2.2‖) → ∀ x : Square,
      2 * ⟪m.toLp F,x⟫ ≤ κ * (multi h δ).loss δ x + κ * ‖m.toLp F‖^2 := by
  filter_upwards [self_mem_nhdsWithin,fast_rate k] with δ p l
  intro n h F d m j x
  obtain ⟨v,e,b⟩ := inverse (δ:=δ) h d m (κ:=κ) fun z f => l _ (j z f)
  exact absorb (multi_paired h δ) p k x v _ e b

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCost
public import PlasmaLean.Design.CircularMovingGraphRelColumnReference

/-! # Vanishing of transverse derivatives under local phase symmetry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {g : Phase → ℝ} {χ : Space → ℝ} {v a : Space}

theorem side_deriv (i : Integrable g ν) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ)
    (a v : Space) :
    Integrable (fun z : Phase => g z * fderiv ℝ χ (z.1-a) v) ν ∧
    HasDerivAt (fun t : ℝ => ∫ z, g z * χ (z.1-a+t • v) ∂ν)
      (∫ z, g z * fderiv ℝ χ (z.1-a) v ∂ν) 0 := by
  have d := c.continuous_fderiv (by simp)
  obtain ⟨M,b⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨K,r⟩ := (k.fderiv ℝ).exists_bound_of_continuous d
  let f := fun t : ℝ => fun z : Phase => g z * χ (z.1-a+t • v)
  let y := fun t : ℝ => fun z : Phase => g z * fderiv ℝ χ (z.1-a+t • v) v
  have m (t : ℝ) : AEStronglyMeasurable (fun z : Phase => χ (z.1-a+t • v)) ν :=
    (c.continuous.comp (by fun_prop : Continuous (fun z : Phase => z.1-a+t • v))).aestronglyMeasurable
  have n : AEStronglyMeasurable (y 0) ν :=
    i.aestronglyMeasurable.mul (show Continuous
      (fun z : Phase => fderiv ℝ χ (z.1-a+(0:ℝ) • v) v) by fun_prop).aestronglyMeasurable
  have v' : ∀ᵐ z ∂ν, ∀ t ∈ univ, ‖y t z‖ ≤ ‖g z‖ * (K*‖v‖) := by
    filter_upwards with z t _
    dsimp only [y]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right (r _) (norm_nonneg _))) (norm_nonneg _)
  have q := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := y)
    (x₀ := 0) (μ := ν) univ_mem (Eventually.of_forall fun t =>
      i.aestronglyMeasurable.mul (m t))
    (i.mul_bdd (m 0) (ae_of_all _ fun _ => b _)) n v' (i.norm.mul_const _) (by
      filter_upwards with z t _
      have h : HasDerivAt (fun s : ℝ => z.1-a+s • v) v t := by
        simpa using (((hasDerivAt_id' t).smul_const v).const_add (z.1-a))
      exact (((c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).const_mul (g z)))
  simpa only [y,f,zero_smul,add_zero] using q

def Parallel (w : Total) (b : ℝ) :=
  ∀ y : Space, ⟪y,axis⟫ = 0 → ‖y‖ ≤ 1 →
    ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 b → w (z.1+y,z.2) = w z

theorem Parallel.cancel {w : Total} {b : ℝ} (h : Parallel w b)
    (M : Species.Momentum → ℝ) (i : Integrable (fun z : Phase => w z * M z.2) ν)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (off : ∀ x, χ (x-a) ≠ 0 → ‖x‖ ≤ b)
    (e : ⟪v,axis⟫ = 0) :
    (∫ z, w z * M z.2 * fderiv ℝ χ (z.1-a) v ∂ν) = 0 := by
  let W := fun z : Phase => w z * M z.2
  let J := fun t : ℝ => ∫ z, W z * χ (z.1-a+t • v) ∂ν
  apply (side_deriv i c k a v).2.unique
  have l : J =ᶠ[𝓝 0] fun _ => J 0 := by
    have d : ∀ᶠ t : ℝ in 𝓝 0, ‖-(t • v)‖ ≤ 1 :=
      ((show Continuous (fun t : ℝ => ‖-(t • v)‖) by fun_prop).continuousAt.eventually
        (ge_mem_nhds (by simp : ‖-((0:ℝ) • v)‖ < 1)))
    filter_upwards [d] with t ht
    have o := h (-(t • v)) (by simp [real_inner_smul_left,e]) ht
    have me : MeasurableEmbedding (shift (-(t • v))) :=
      (MeasurableEquiv.addRight _).measurableEmbedding.prodMap MeasurableEmbedding.id
    unfold J
    rw [← (mp (-(t • v))).integral_comp me (fun z => W z * χ (z.1-a+t • v))]
    apply integral_congr_ae
    filter_upwards [o] with z l
    simp only [W,shift,zero_smul,add_zero,show z.1 + -(t • v) - a + t • v = z.1-a by abel]
    by_cases r : χ (z.1-a) = 0
    · simp [r]
    rw [l (mem_closedBall_zero_iff.mpr (off _ r))]
  exact (hasDerivAt_const (0:ℝ) (J 0)).congr_of_eventuallyEq l

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

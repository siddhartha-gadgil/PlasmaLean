/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingWitness

/-! # Control by the fixed arrival marginal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : Relation X Y} {F : envelope X ν →ₗ[ℝ] ℝ} {π : Measure (X × Y)}
variable {g j : Y → ℝ}

theorem Witness.pulled (p : Witness R μ ν F π) (k : Integrable g ν) :
    Integrable (fun z => g z.2) π ∧ (∫ z, g z.2 ∂π) = ∫ y, g y ∂ν := by
  rw [← p.second] at k ⊢
  exact ⟨k.comp_measurable measurable_snd,
    (integral_map measurable_snd.aemeasurable k.aestronglyMeasurable).symm⟩

theorem Witness.product (p : Witness R μ ν F π) (a : C(X,ℝ)) (k : Integrable g ν) :
    Integrable (fun z => a z.1 * g z.2) π :=
  (p.pulled k).1.bdd_mul (a.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun _ => a.norm_coe_le_norm _)

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem point_bound (a : C(X,ℝ)) (z : X × Y) :
    |a z.1 * g z.2 - a z.1 * j z.2| ≤ ‖a‖ * ‖g z.2 - j z.2‖ := by
  rw [← mul_sub,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)

theorem Witness.close_tensor (p : Witness R μ ν F π) (a : C(X,ℝ)) (k : Integrable g ν)
    (c : Continuous j) (l : Integrable j ν) :
    |F (weighted a g k) - ∫ z, a z.1 * g z.2 ∂π| ≤
      2 * (‖a‖ * ∫ y, ‖g y - j y‖ ∂ν) := by
  let b (y : Y) := ‖a‖ * ‖g y - j y‖
  have d : Integrable b ν := (k.sub l).norm.const_mul _
  have e : (∫ y, b y ∂ν) = ‖a‖ * ∫ y, ‖g y - j y‖ ∂ν := integral_const_mul _ _
  rw [← e,two_mul]
  refine (abs_sub_le _ (F (weighted a j l)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact p.control d fun z => point_bound a (g:=g) (j:=j) z
  rw [p.tensor a c l,abs_sub_comm,← integral_sub (p.product a k) (p.product a l),
    ← (p.pulled d).2,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (p.pulled d).1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    exact point_bound a (g:=g) (j:=j) z)

theorem Witness.represent (p : Witness R μ ν F π) (a : C(X,ℝ)) (k : Integrable g ν) :
    F (weighted a g k) = ∫ z, a z.1 * g z.2 ∂π := by
  have q (ε : ℝ) (u : 0 < ε) : |F (weighted a g k) - ∫ z, a z.1 * g z.2 ∂π| ≤
      2 * (‖a‖ * ε) := by
    obtain ⟨j,_,b,c,w⟩ := k.exists_hasCompactSupport_integral_sub_le u
    exact (p.close_tensor a k c w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left b (norm_nonneg _)) (by norm_num))
  have c : Continuous (fun ε : ℝ => 2 * (‖a‖ * ε)) := by fun_prop
  have b : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using
    (ge_of_tendsto (c.continuousWithinAt (x:=0) (s:=Ioi 0)) (b.mono q))

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

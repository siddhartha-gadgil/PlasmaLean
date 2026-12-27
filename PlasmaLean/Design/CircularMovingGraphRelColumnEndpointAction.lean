/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSource

/-! # Uniform bounds for the complete kinetic generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {P : Parameters} {C L D : ℝ} {u : Cell} {f : Species.Momentum → ℝ}
    {ν : Fin 6 → Space → ℝ}

def angularProbe (ν : Fin 6 → Space → ℝ) (f : Species.Momentum → ℝ)
    (y : Species.Momentum) :=
  ν y.1 y.2 * AngleTest.lap (fun p => f (y.1,p)) y.2

theorem angularProbe_integrable (hf : Kinetic.Probe f)
    (r : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i)) :
    IntegrableOn (angularProbe ν f) (CapLocal.slab L) Species.μ := by
  have c (i) : ContDiff ℝ 2 (fun p => f (i,p)) := (hf i).1.of_le (by simp)
  have m : Measurable (angularProbe ν f) := measurable_from_prod_countable_right fun i =>
    (r i).choose_spec.1.mul (AngleTest.lap_cont (c i)).measurable
  rw [IntegrableOn,Species.μ,CapLocal.slab,← Measure.prod_restrict,Measure.restrict_univ]
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun i => ?_,
    integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  exact (AngleTest.integrable (c i) (r i).choose_spec).1.mono_set
    (closedBall_subset_ball (lt_add_one L))

/-- The momentum action has an integrable majorant on the common
support. The angular estimate allows an inverse-cube rate at zero. -/
theorem action_probe_bound (e D : ℝ) (P : Parameters) (C : ℝ) (pc : 0 ≤ C)
    (hf : Kinetic.Probe f) (r : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u, Kinetic.Packed P C L u →
      ∀ E B : Space, ‖E‖ ≤ D → ‖B‖ ≤ D →
        ‖integralTest (Kinetic.action e E B ν f) u‖ ≤ N := by
  let g (y : Species.Momentum) := fderiv ℝ (fun p => f (y.1,p)) y.2
  have c : Continuous g := continuous_prod_of_discrete_left.mpr fun i =>
    (hf i).1.continuous_fderiv (by simp)
  obtain ⟨A,b⟩ := (CapLocal.slab_compact L).exists_bound_of_continuousOn c.continuousOn
  let K := |A| * (‖charges e‖ * (|D|+|D|))
  let j := (CapLocal.slab L).indicator (fun y => C * (K + ‖angularProbe ν f y‖))
  have a : IntegrableOn (fun _ => K) (CapLocal.slab L) Species.μ :=
    integrableOn_const (CapLocal.slab_compact L).measure_lt_top.ne
  have i : Integrable j Species.μ := (integrable_indicator_iff
    (CapLocal.slab_compact L).measurableSet).mpr
      ((a.add (angularProbe_integrable hf r).norm).const_mul C)
  refine ⟨∫ y, j y ∂Species.μ,integral_nonneg (indicator_nonneg
    (fun _ _ => mul_nonneg pc (add_nonneg (by unfold K; positivity) (norm_nonneg _)))),?_⟩
  intro u h E B hE hB
  apply norm_integral_le_of_norm_le i
  filter_upwards [h.box,h.support] with y m s
  by_cases o : y ∈ CapLocal.slab L
  · rw [show j y = _ from indicator_of_mem o _,norm_mul,Real.norm_of_nonneg m.1]
    apply mul_le_mul m.2 _ (norm_nonneg _) pc
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul ((b y o).trans (le_abs_self _)) _ (norm_nonneg _) (abs_nonneg _)
    rw [norm_smul]
    apply mul_le_mul (norm_le_pi_norm _ _) _ (norm_nonneg _) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add (hE.trans (le_abs_self _))
      ((norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (V_bound (masses_pos y.1) y.2)).trans (hB.trans (le_abs_self _)))))
  rw [show j y = 0 from indicator_of_notMem o _,s (fun d => o ⟨mem_univ _,d⟩),zero_mul,norm_zero]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

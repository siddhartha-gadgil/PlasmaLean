/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothKernel
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel

variable (k : Kernel)

theorem shift_integrable (J : Current) : Integrable (fun y => k.shift y (J y)) := by
  refine ((L1.integrable_coeFn J).norm.const_mul k.size).mono'
    (k.shift_cont.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable J))) ?_
  exact ae_of_all _ fun y => (k.shift_norm _ _).le

def source (J : Current) : State := ∫ y, k.shift y (J y)

theorem source_bound (J : Current) : ‖k.source J‖ ≤ k.size * ‖J‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [shift_norm,integral_const_mul,L1.norm_eq_integral_norm]

theorem source_sub (J H : Current) : k.source (J-H) = k.source J - k.source H := by
  unfold source
  rw [← integral_sub (k.shift_integrable J) (k.shift_integrable H)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub J H] with y e
  rw [e,Pi.sub_apply,shift_sub]

theorem source_cont : Continuous k.source := by
  refine LipschitzWith.continuous (K:=k.size.toNNReal) (LipschitzWith.of_dist_le_mul ?_)
  intro J H
  rw [dist_eq_norm,dist_eq_norm,← source_sub]
  exact (k.source_bound _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

theorem source_compact {K : Set Space} (cp : IsCompact K) {M : ℝ} (p : 0 < M) :
    ∃ T : Set State, IsCompact T ∧ ∀ J : Current, ‖J‖ ≤ M →
      (∀ᵐ y, y ∉ K → J y = 0) → k.source J ∈ T := by
  let B := insert (0:State) ((fun x : Space × Fiber => k.shift x.1 x.2) ''
    (K ×ˢ Metric.closedBall 0 M))
  have b : IsCompact B := ((cp.prod (isCompact_closedBall _ _)).image k.shift_cont).insert _
  let T := closure (convexHull ℝ B)
  have inc : B ⊆ T := (subset_convexHull ℝ _).trans subset_closure
  refine ⟨T,compact_convex_orbit b,fun J j supp => ?_⟩
  by_contra h
  obtain ⟨f,r,q,g⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ B).closure isClosed_closure h
  have n : r < 0 := by simpa using g 0 (inc (mem_insert _ _))
  have a : ∀ᵐ y, (r/M)*‖J y‖ ≤ f (k.shift y (J y)) := by
    filter_upwards [supp] with y hy
    by_cases z : J y = 0
    · have m := k.shift_smul y 0 0
      simp only [smul_zero,zero_smul] at m
      simp [z,m]
    have i := norm_pos_iff.mpr z
    have u : (M / ‖J y‖) • J y ∈ Metric.closedBall (0:Fiber) M := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
        (by positivity : 0 ≤ M/‖J y‖),div_mul_cancel₀ _ i.ne']
    have e := g _ (inc (mem_insert_of_mem _ ⟨(y,(M / ‖J y‖) • J y),
      ⟨by_contra fun m => z (hy m),u⟩,rfl⟩))
    change r < f (k.shift y ((M/‖J y‖) • J y)) at e
    rw [shift_smul,map_smul,smul_eq_mul] at e
    field_simp at e ⊢
    linarith
  have w := integral_mono_ae ((L1.integrable_coeFn J).norm.const_mul (r/M))
    (f.integrable_comp (k.shift_integrable J)) a
  rw [integral_const_mul,← L1.norm_eq_integral_norm,
    f.integral_comp_comm (k.shift_integrable J)] at w
  exact (not_lt.mpr ((show r ≤ r/M*‖J‖ from by
    field_simp; nlinarith).trans w)) q

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

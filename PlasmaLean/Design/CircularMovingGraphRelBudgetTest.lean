/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetCompact

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r

theorem cut {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) :
    ∃ ψ : Weight, (∀ i, ContDiff ℝ 1 (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
    ∀ t ∈ Icc 0 T, moment ψ t (f t) = moment φ t (f t) ∧
      moment ψ t (a.net h δ t (f t)) = moment φ t (a.net h δ t (f t)) ∧
      moment (stream m q (E k p u) (B k p D u) ψ) t (f t) =
      moment (stream m q (E k p u) (B k p D u) φ) t (f t) := by
  obtain ⟨C,cp,s⟩ := r.support
  obtain ⟨L,b⟩ := cp.exists_bound_of_continuousOn continuous_id.continuousOn
  let χ : ContDiffBump (0 : ℝ × Point) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let ψ : Weight := fun i y => χ y * φ i y
  have e (i) (y) (_hy : y ∈ C) : ψ i =ᶠ[𝓝 y] φ i := by
    have l : dist y 0 < χ.rIn := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt ((b y ‹y ∈ C›).trans (le_abs_self L)) (lt_add_one _)
    filter_upwards [closedBall_mem_nhds_of_mem l] with w hw
    simp [ψ,χ.one_of_mem_closedBall hw]
  refine ⟨ψ,fun i => (χ.contDiff (n:=1)).mul (c i),
    fun i => χ.hasCompactSupport.mul_right,fun t ht => ?_⟩
  refine ⟨?_,?_,?_⟩ <;> apply integral_congr_ae <;> filter_upwards [s t ht] with z h₀
  all_goals
    by_cases j : (t,z.1,z.2.2) ∈ C
    · have d := e z.2.1 _ j
      simp only [eval,stream,d.eq_of_nhds,d.fderiv_eq]
    · simp only [(h₀ j).1,(h₀ j).2,zero_mul]

theorem test_identity {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    moment φ t (f t) = moment φ 0 x₀ + (∫ v in (0:ℝ)..t, moment φ v (a.net h δ v (f v))) +
      ∫ v in (0:ℝ)..t, moment (stream m q (E k p u) (B k p D u) φ) v (f v) := by
  obtain ⟨ψ,d,s,w⟩ := r.cut c
  have w₀ := (w 0 ⟨le_rfl,p⟩).1
  rw [r.initial] at w₀
  have a₁ := (Test.continuous_moment (φ := ψ) ⟨fun i => (d i).continuous,s⟩ r.net_cont)
  have a₂ := (stream_test m q (E k p u) (B k p D u) d s pm).continuous_moment
    r.evolution.equation.cont
  rw [← (w t ht).1,r.compact_identity d s ht,w₀,add_assoc]
  have g : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_add (a₁.intervalIntegrable _ _) (a₂.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (fun v hv => (w v (g hv)).2.1),
      intervalIntegral.integral_congr (fun v hv => (w v (g hv)).2.2)]

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

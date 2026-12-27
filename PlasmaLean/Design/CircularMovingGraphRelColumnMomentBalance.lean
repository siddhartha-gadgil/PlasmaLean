/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentStream

/-! # Prescribed field solutions on a common compact support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
variable {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {x₀ : Total} {f : ℝ → Total}
    (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)

include r
theorem test_identity (sf : Supported T f) (sg : Supported T (fun v => a.net h δ v (f v)))
    {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Pulse.moment φ t (f t) = Pulse.moment φ 0 x₀ +
      (∫ v in (0:ℝ)..t, Pulse.moment φ v (a.net h δ v (f v))) +
      ∫ v in (0:ℝ)..t, Pulse.moment (stream m q D H φ) v (f v) := by
  obtain ⟨A,ca,sa⟩ := sf
  obtain ⟨B,cb,sb⟩ := sg
  let C := A ∪ B
  have cp : IsCompact C := ca.union cb
  have s : ∀ v ∈ Icc 0 T, ∀ᵐ z ∂ν, (v,z.1,z.2.2) ∉ C →
      f v z = 0 ∧ a.net h δ v (f v) z = 0 := by
    intro v hv
    filter_upwards [sa v hv,sb v hv] with z l j u
    exact ⟨l (fun x => u (.inl x)),j (fun x => u (.inr x))⟩
  have cut : ∃ ψ : Weight, (∀ i, ContDiff ℝ 1 (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
    ∀ t ∈ Icc 0 T, Pulse.moment ψ t (f t) = Pulse.moment φ t (f t) ∧
      Pulse.moment ψ t (a.net h δ t (f t)) = Pulse.moment φ t (a.net h δ t (f t)) ∧
      Pulse.moment (stream m q D H ψ) t (f t) = Pulse.moment (stream m q D H φ) t (f t) := by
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

  obtain ⟨ψ,d,s,w⟩ := cut
  have w₀ := (w 0 ⟨le_rfl,ht.1.trans ht.2⟩).1
  rw [r.initial (streaming m q pm D H) (ht.1.trans ht.2)] at w₀
  have a₁ := (Pulse.Test.continuous_moment (φ := ψ) ⟨fun i => (d i).continuous,s⟩ (((Pulse.gain a h δ).along r.cont).sub (r.cont.const_smul (ρ+δ⁻¹))))
  have a₂ := (stream_test m q D H d s pm).continuous_moment
    r.cont
  rw [← (w t ht).1,compact_identity r d s ht,w₀,add_assoc]
  have g : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  change Continuous (fun v => Pulse.moment ψ v (a.net h δ v (f v))) at a₁
  rw [intervalIntegral.integral_add (a₁.intervalIntegrable _ _) (a₂.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (fun v hv => (w v (g hv)).2.1),
      intervalIntegral.integral_congr (fun v hv => (w v (g hv)).2.2)]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

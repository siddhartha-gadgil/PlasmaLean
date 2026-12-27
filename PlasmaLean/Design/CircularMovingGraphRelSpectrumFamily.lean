/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumTrim

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox complexify)
theorem common_ae {f : ℕ → ℕ → Spacetime → ℂ} (l : ∀ n j, MemLp (f n j) 2 volume)
    (sub : ∀ j, ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Lp ℂ 2 volume,
      Tendsto (fun n => ∫ x, ‖f (z (r n)) j x - g x‖^2) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : ℕ → Lp ℂ 2 volume,
      ∀ᵐ x, ∀ j, Tendsto (fun n => f (r n) j x) atTop (𝓝 (g j x)) := by
  let F := fun n j => (l n j).toLp _
  have d : ∀ n j (g : Lp ℂ 2 volume), dist (F n j) g ^2 = ∫ x, ‖f n j x - g x‖^2 := by
    intro n j g
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F n j) g,(l n j).coeFn_toLp] with x h₁ h₂
    simp only [real_inner_self_eq_norm_sq,h₁,Pi.sub_apply,F,h₂]
  have w : ∀ j, ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g,
      Tendsto (fun n => F (z (r n)) j) atTop (𝓝 g) := by
    intro j z
    obtain ⟨r,hr,g,h⟩ := sub j z
    refine ⟨r,hr,g,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simp_rw [← d] at h
    simpa [Real.sqrt_sq] using h.sqrt
  obtain ⟨r,hr,g,t⟩ := Average.common w
  have h (j) : Tendsto (fun n => ∫ x, ‖f (r n) j x - g j x‖^2) atTop (𝓝 0) := by
    simpa only [d,zero_pow (by norm_num : 2 ≠ 0)] using (tendsto_iff_dist_tendsto_zero.mp (t j)).pow 2
  obtain ⟨a,ha,e⟩ := Average.extract (f:=fun n => f (r n)) (fun n => l (r n)) h
  exact ⟨r ∘ a,hr.comp ha,g,e⟩

theorem observable_two {χ : Spacetime → ℂ} {F : XP → ℝ} {L C : ℝ}
    (kc : HasCompactSupport χ) (c : Continuous χ)
    (bf : BoundedBox χ L C (fun z => F z)) {ψ : Space → ℝ} (d : Continuous ψ) :
    MemLp (fun x => χ x * Average.observe L ψ (fun z => F z) x) 2 volume := by
  obtain ⟨K,b⟩ := kc.exists_bound_of_continuous c
  let U := fun z => (F z : ℂ)
  have bu : BoundedBox χ L (K*C) (Average.localize χ U) := by
    refine ⟨(c.measurable.comp measurable_fst).mul bf.1,?_⟩
    filter_upwards [bf.2] with z h
    intro j
    rw [Average.localize,norm_mul]
    exact mul_le_mul (b z.1) (h j) (norm_nonneg _) ((norm_nonneg _).trans (b z.1))
  have iu := bu.global kc (fun w hw => by simp [Average.localize,image_eq_zero_of_notMem_tsupport hw])
  obtain ⟨_,y⟩ := (isCompact_closedBall (0 : Space) L).exists_bound_of_continuousOn d.continuousOn
  have eq : ∀ x, Average.observe L ψ (Average.localize χ U) x = χ x * Average.observe L ψ U x := by
    intro x
    simp only [Average.observe,Average.mode,Average.localize,Complex.real_smul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
  have m := (Average.observe_bound bu.1 d y iu.1 iu.2.1).2.1
  rw [funext eq] at m
  exact m

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

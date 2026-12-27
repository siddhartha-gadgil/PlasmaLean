/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationPair
public import PlasmaLean.Design.CircularMovingGraphBurnPanelLaunch

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


private theorem zero_fourth (x : Space) :
    iteratedFDeriv ℝ 4 centeredRadius x = 0 := by
  rw [← norm_eq_zero]
  unfold centeredRadius
  rw [iteratedFDeriv_sub_const_apply (by norm_num : 1 ≤ 4),
    ← norm_iteratedFDeriv_fderiv (n:=3),fderiv_norm_sq,
    ← norm_iteratedFDeriv_fderiv (n:=2)]
  let B : Space →L[ℝ] Space →L[ℝ] ℝ := 2 • innerSL ℝ
  have h : fderiv ℝ (⇑B) = fun _ => B := funext fun _ => B.hasFDerivAt.fderiv
  change ‖iteratedFDeriv ℝ 2 (fderiv ℝ (⇑B)) x‖ = 0
  rw [h,iteratedFDeriv_succ_const 1]
  simp

theorem radialRest_regular {f : Space → ℝ} (cf : ContDiff ℝ 4 f)
    (kf : HasCompactSupport f) (m d : ℝ) :
    ContDiff ℝ 4 (radialRest f m d) ∧
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ 4 (radialRest f m d) x‖ ≤ C := by
  have cq : ContDiff ℝ 4 centeredRadius := (contDiff_id.norm_sq (𝕜:=ℝ)).sub contDiff_const
  obtain ⟨C,b⟩ := (kf.iteratedFDeriv (𝕜:=ℝ) 4).exists_bound_of_continuous
    (cf.continuous_iteratedFDeriv (by norm_num))
  refine ⟨by unfold radialRest; fun_prop,C,?_⟩
  intro x
  unfold radialRest
  rw [iteratedFDeriv_sub_const_apply (by norm_num : 1 ≤ 4)]
  change ‖iteratedFDeriv ℝ 4 (fun y => f y - (d • centeredRadius) y) x‖ ≤ C
  rw [fun_iteratedFDeriv_sub_apply (cf.contDiffAt) (show ContDiffAt ℝ 4 (d • centeredRadius) x
      from (cq.const_smul d).contDiffAt)]
  rw [iteratedFDeriv_const_smul_apply cq.contDiffAt,zero_fourth,smul_zero,sub_zero]
  exact b x

theorem physical_relative {d t T : ℝ} (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (x y : Space) :
    relative d t (physicalPair d t T (x,y)) =
      energyAt T (√(t/(d+t)) • x - √(d/(d+t)) • y) := by
  have a : √(d*t/(d+t)/T) * (√(d/T))⁻¹ = √(t/(d+t)) := by
    rw [← sqrt_inv,← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have b : √(d*t/(d+t)/T) * (√(t/T))⁻¹ = √(d/(d+t)) := by
    rw [← sqrt_inv,← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have e := (normalized hd ht hT (physicalPair d t T (x,y))).1
  change ‖√(d*t/(d+t)/T) • ((√(d/T))⁻¹ • x - (√(t/T))⁻¹ • y)‖^2 = _ at e
  rw [smul_sub,← mul_smul,← mul_smul,a,b] at e
  rw [energyAt,e,mul_div_cancel₀ _ hT.ne']

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

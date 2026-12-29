/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlot

/-! # The angular profile has a uniform spatial and momentum derivative bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i) {s : ℝ}


include l

theorem launch_derivative (z : Phase₀) :
    derivative (launch x q D) z = ∑ k, fderiv ℝ
      (fun y : Space × Space => piece x q D k z.2.1 y.1 y.2) (z.1,z.2.2) := by
  rw [derivative,show slot (launch x q D) z.2.1 = fun y =>
      ∑ k, piece x q D k z.2.1 y.1 y.2 from funext fun _ =>
        (launch_sum x q D z.2.1 _ _).symm]
  exact fderiv_fun_sum fun k _ => (piece_smooth l k z.2.1).differentiable (by simp) _

theorem derivative_uniform :
    ∃ A > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ s : ℝ, 0 ≤ s → ∀ z : Phase₀,
      ‖derivative (angular x q D (fun i r => α i / r^3) s) z‖ ≤ A := by
  choose h a using piece_lipschitz l
  obtain ⟨A,b⟩ := (Set.finite_range (fun k : Mode × Fin 6 => (h k.1 k.2:ℝ))).bddAbove
  obtain ⟨B,w,m⟩ := piece_linear l
  have e : 0 ≤ A := (h .scalar 0).coe_nonneg.trans (b ⟨(.scalar,0),rfl⟩)
  have j (k : Mode) (i : Fin 6) (y : Space × Space) :
      ‖fderiv ℝ (fun y : Space × Space => piece x q D k i y.1 y.2) y‖ ≤ A :=
    (norm_fderiv_le_of_lipschitz ℝ (a k i)).trans (b ⟨(k,i),rfl⟩)
  refine ⟨∑ _k : Mode, (A+B*3), ?_,?_⟩
  · rw [sum_four]
    positivity
  intro α p s hs z
  rcases hs.eq_or_lt with r|r
  · rw [← r,angular_zero,launch_derivative l]
    exact (norm_sum_le ..).trans <| Finset.sum_le_sum fun k _ =>
      (j k _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [derivative_eq l p r]
  refine (norm_sum_le ..).trans <| Finset.sum_le_sum fun k _ =>
    (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (damp_bound (mul_nonneg (level_nonneg _) (p _)) r _)).trans (j _ _ _)

  · by_cases a : k = .scalar
    · simp [a,level,damp_zero]
      positivity
    · rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (m k a _ _ _) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (damp_gradient
        (mul_nonneg (level_nonneg _) (p _)) r (z.1,z.2.2)) w.le

include p

theorem derivative_limit {z : Phase₀} (h : z.2.2 ≠ 0) :
    Tendsto (fun s => derivative (angular x q D (fun i r => α i / r^3) s) z)
      (𝓝[>] 0) (𝓝 (derivative (launch x q D) z)) := by
  rw [launch_derivative l]
  let F (s : ℝ) (k : Mode) := damp (level k*α z.2.1) s z.2.2 •
      fderiv ℝ (fun y : Space × Space => piece x q D k z.2.1 y.1 y.2) (z.1,z.2.2) +
      piece x q D k z.2.1 z.1 z.2.2 • fderiv ℝ
        (fun y : Space × Space => damp (level k*α z.2.1) s y.2) (z.1,z.2.2)
  have a : (fun s => derivative (angular x q D (fun i r => α i / r^3) s) z) =ᶠ[𝓝[>] 0]
      (fun s => ∑ k, F s k) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact derivative_eq l p hs z
  apply Tendsto.congr' a.symm
  refine tendsto_finsetSum _ fun k _ => ?_
  have n := mul_nonneg (level_nonneg k) (p z.2.1)
  have d : Tendsto (fun s => damp (level k*α z.2.1) s z.2.2) (𝓝[>] 0) (𝓝 1) := by
    have u := ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=0) (s:=Ioi (0:ℝ)))).const_mul
      (-(level k*α z.2.1/‖z.2.2‖^3))).rexp
    rw [mul_zero,Real.exp_zero] at u
    apply u.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (damp_eq n hs h).symm
  let C := fderiv ℝ (fun y : Space × Space => piece x q D k z.2.1 y.1 y.2) (z.1,z.2.2)
  have g := damp_gradient_zero n (y := (z.1,z.2.2)) h
  simpa only [one_smul,smul_zero,add_zero] using
    (d.smul (tendsto_const_nhds (x:=C))).add
      ((tendsto_const_nhds (x:=piece x q D k z.2.1 z.1 z.2.2)).smul g)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpin

/-! # A maximum principle on momentum spheres for the exact angular layer -/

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

variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)

/-- Pointwise convergence of the angular jump generator requires only a
finite frequency at this momentum, with no bound near the origin. -/
theorem angular_limit (x : Zone r c 1) (e : ℝ) (W : Data)
    (ν : Fin 6 → ℝ → ℝ) (s : ℝ) (z : Species.Phase) (p : 0 ≤ ν z.2.1 ‖z.2.2‖) :
    Tendsto (fun γ => jump ν γ (angular x e W ν s) z) (𝓝[>] (0:ℝ))
      (𝓝 (Angular.speed x e W ν s z)) := by
  simp_rw [angular_jump]
  unfold Angular.speed Angular.weighted
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (((rate_limit k p).neg.const_mul _).mul_const _)

/-- Angular diffusion cannot decrease a minimum on a fixed sphere. -/
theorem minimum_speed (x : Zone r c 1) (e : ℝ) (W : Data)
    (ν : Fin 6 → ℝ → ℝ) (s : ℝ) (z : Species.Phase) (p : 0 ≤ ν z.2.1 ‖z.2.2‖)
    (b : ℝ) (h : ∀ q : Space, ‖q‖ = ‖z.2.2‖ →
        b * angular x e W ν s z ≤ b * angular x e W ν s (z.1,z.2.1,q)) :
    0 ≤ b * Angular.speed x e W ν s z := by
  apply ge_of_tendsto ((angular_limit x e W ν s z p).const_mul b)
  filter_upwards [self_mem_nhdsWithin] with γ pos
  let θ := angularStep (ν z.2.1 ‖z.2.2‖) γ
  let f := angular x e W ν s
  change 0 ≤ b * (((∑ k : Turn, f (z.1,z.2.1,Bath.turn θ k z.2.2))/6 - f z) / γ)
  rw [← mul_div_assoc,mul_sub,← mul_div_assoc,Finset.mul_sum]
  refine div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr ?_)) (le_of_lt (show 0 < γ from pos))
  have m : ∑ _ : Turn, b*f z = b*f z*6 := by simp [Turn]; ring
  rw [← m]
  exact Finset.sum_le_sum fun k _ => h _ ((turnLinear θ k).norm_map z.2.2)

theorem time_minimum {f : ℝ → ℝ} {a s : ℝ} (p : 0 < s)
    (u : HasDerivAt f a s) (h : ∀ t ∈ Icc 0 s, f s ≤ f t) : a ≤ 0 := by
  apply le_of_tendsto u.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_lt_zero.mpr p))] with t q k
  change t < 0 at q
  change -s < t at k
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr q.le)
    (sub_nonneg.mpr (h _ ⟨by linarith,by linarith⟩))

include l in
/-- Every affine inequality enjoyed by the incoming population on a
momentum sphere holds throughout the explicit initial layer. -/
theorem enclosed {t a b : ℝ} (u : 0 ≤ t) (α : Fin 6 → ℝ) (n : ∀ i, 0 ≤ α i)
    (z : Space) (i : Fin 6) (p : Space)
    (h : ∀ q : Space, ‖q‖ = ‖p‖ → 0 ≤ a + b * launch x e W (z,i,q)) :
    0 ≤ a + b * spin x e W α t (z,i,p) := by
  let ν := fun (_ : Fin 6) (_ : ℝ) => α i / ‖p‖^3
  let E := angular x e W ν
  let g := fun s : ℝ × Space => Real.exp (-s.1) * (a + b * E s.1 (z,i,s.2))
  have hE : Continuous (fun s : ℝ × Space => E s.1 (z,i,s.2)) := by
    change Continuous (fun s : ℝ × Space => ∑ k, Real.exp (-(level k * (α i/‖p‖^3))*s.1) *
      piece x e W k i z s.2)
    apply continuous_finsetSum
    intro k _
    apply Continuous.mul
    · fun_prop
    have hc := (piece_smooth l k i).continuous.comp (show Continuous (fun s : ℝ × Space => (z,s.2)) by fun_prop)
    simp only [Function.comp_def] at hc
    exact hc
  have hg : Continuous g := (continuous_fst.neg.rexp).mul (continuous_const.add (continuous_const.mul hE))
  have a₀ : (t,p) ∈ Icc (0:ℝ) t ×ˢ sphere (0:Space) ‖p‖ := ⟨⟨u,le_rfl⟩,by simp⟩
  obtain ⟨⟨s,q⟩,⟨⟨hs,hst⟩,hq⟩,m⟩ :=
    (isCompact_Icc.prod (isCompact_sphere (0:Space) ‖p‖)).exists_isMinOn
      ⟨_,a₀⟩ hg.continuousOn
  have rq : ‖q‖ = ‖p‖ := by simpa using hq
  have pos : 0 ≤ a + b * E s (z,i,q) := by
    rcases (show 0 ≤ s from hs).eq_or_lt with l | l
    · rw [← l]
      unfold E
      rw [angular_zero]
      exact h q rq
    have d := (speed_ode x e W ν s (z,i,q)).const_mul b
    have ds := ((hasDerivAt_id' s).neg.exp).mul (d.const_add a)
    have dn := time_minimum l ds (fun r pr => m (show (r,q) ∈ _ from
      ⟨⟨pr.1,pr.2.trans hst⟩,hq⟩))
    have w : 0 ≤ b * Angular.speed x e W ν s (z,i,q) := by
      refine minimum_speed x e W ν s _ (div_nonneg (n i) (by positivity)) b ?_
      intro v rv
      have g₀ := m (show (s,v) ∈ _ from
        ⟨⟨hs,hst⟩,show v ∈ sphere (0:Space) ‖p‖ by simpa using rv.trans rq⟩)
      exact le_of_add_le_add_left (le_of_mul_le_mul_left g₀ (Real.exp_pos (-s)))
    change Real.exp (-s)* -1 * (a+b*E s (z,i,q)) +
      Real.exp (-s)*(b*Angular.speed x e W ν s (z,i,q)) ≤ 0 at dn
    exact le_trans w (le_of_mul_le_mul_left (by linarith) (Real.exp_pos (-s)))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t))
  rw [mul_zero]
  exact (mul_nonneg (Real.exp_pos (-s)).le pos).trans (m a₀)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

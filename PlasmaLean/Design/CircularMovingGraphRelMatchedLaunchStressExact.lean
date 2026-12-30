/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressData

/-! # Recovering the symmetric pressure tensor by polarization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
namespace LaunchStress
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q P l Rₘ C : ℝ}
variable {J : Space} {S : Space →ₗ[ℝ] Space} {f : Flight.Species.Seed (charges q)}


theorem polarization (f : Flight.Species.Seed (charges q)) (e t : Space) :
    ⟪e+t,particleRow f.val (e+t)⟫ =
      ⟪e,particleRow f.val e⟫ + 2*⟪t,particleRow f.val e⟫ + ⟪t,particleRow f.val t⟫ := by
  simp only [row_pair]
  have i := paired_integrable f e e
  have j := (paired_integrable f e t).const_mul 2
  have k := paired_integrable f t t
  rw [← integral_const_mul,← integral_add i j]
  erw [← integral_add (i.add j) k]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.add_apply,stressTest,Profile.speedVector,real_inner_smul_right,inner_add_left]
  ring

theorem diagonal (h : Prepared z q l P Rₘ C J S f) (e : Space) :
    ⟪e,particleRow f.val e⟫ = P * ‖e‖^2 + ⟪S e,e⟫ := by
  rw [row_pair,integral_prod _ (paired_integrable f e e),integral_count]
  rw [h.profile]
  simp [Fin.sum_univ_succ,Densities.val]
  rw [← add_assoc]
  exact h.physical.moments.stress e

theorem moment_zero (h : Prepared z q l P Rₘ C J S f) :
    particleMomentum f.val = 0 := by
  apply ext_inner_left ℝ
  intro e
  have i : Integrable (fun y => f.val y • y.2) Flight.Species.μ :=
    (f.cont.smul continuous_snd).integrable_of_hasCompactSupport f.compact.smul_right
  have j : Integrable (fun y => f.val y * ⟪e,y.2⟫) Flight.Species.μ :=
    (f.cont.mul (continuous_const.inner continuous_snd)
      ).integrable_of_hasCompactSupport f.compact.mul_right
  rw [particleMomentum,inner_zero_right,← integral_inner i]
  simp_rw [real_inner_smul_right]
  rw [integral_prod _ j,integral_count,h.profile]
  simp [Fin.sum_univ_succ,Densities.val]
  rw [← add_assoc]
  exact h.physical.moments.rest e

theorem actual (h : Prepared z q l P Rₘ C J S f)
    (s : ∀ e t, ⟪S e,t⟫ = ⟪e,S t⟫) (e : Space) :
    particleRow f.val e = P • e+S e := by
  apply ext_inner_left ℝ
  intro t
  have j := polarization f e t
  rw [diagonal h,diagonal h,diagonal h,map_add,inner_add_left,inner_add_right,inner_add_right,
    norm_add_sq_real] at j
  rw [inner_add_right,real_inner_smul_right,real_inner_comm e t,real_inner_comm (S e) t]
  rw [real_inner_comm e (S t),← s e t] at j
  linarith

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

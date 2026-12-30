/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDiagonal

/-! # Full bilinear velocity stress on the anisotropic corrected launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}


theorem polarization (f : Flight.Species.Seed (charges q)) (e t : Space) :
    test f.val (pair q (e+t) (e+t)) =
      test f.val (pair q e e) + 2*test f.val (pair q e t) + test f.val (pair q t t) := by
  have u := test_integrable f (pair_cont q e e)
  have v := (test_integrable f (pair_cont q e t)).const_mul 2
  have w := test_integrable f (pair_cont q t t)
  unfold test
  rw [← integral_const_mul,← integral_add u v]
  erw [← integral_add (u.add v) w]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,pair,inner_add_left]
  ring

def row (b : Mixture) (l P : ℝ) (S : Space →ₗ[ℝ] Space) (e : Space) :=
  isotropic b l P S • e + Z₂ b l • S e

theorem bilinear (h : Prepared z q l P Rₘ C j S f) (p : 0 < l)
    (s : ∀ e t, ⟪S e,t⟫ = ⟪e,S t⟫) (e t : Space) :
    test f.val (pair q e t) = q * ⟪row (calibrated z) l P S e,t⟫ := by
  have j := polarization f e t
  rw [diagonal h p,diagonal h p,diagonal h p,norm_add_sq_real,map_add,
    inner_add_left,inner_add_right,inner_add_right,real_inner_comm e (S t),← s e t] at j
  rw [row,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [j]

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

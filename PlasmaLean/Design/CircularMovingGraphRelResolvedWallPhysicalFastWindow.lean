/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSlice

/-! # Weighted phase integrals over the translated spacetime windows -/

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

open Discrepancy Discrepancy.Comparison
open Average (Spacetime)
open Pulse.Sample Pulse.Transport
open Pulse.Discrepancy.Uniform

def shell (Q : ℝ) (p : Space) := shape (Q+1) ‖p‖

theorem shell_smooth (Q : ℝ) : ContDiff ℝ 1 (shell Q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const :
    ContDiff ℝ 1 (fun p : Space => ‖p‖^2 - (Q+1)^2))

theorem shell_active {Q : ℝ} (p : 0 ≤ Q) (x : Space) (g : Q+2 < ‖x‖) :
    shell Q x = 1 :=
  shape_one (by positivity : 0 ≤ Q+1) (by linarith)

theorem slot_moment {Q : ℝ} {U : Spacetime → Space → ℝ} {X K : Set Space}
    {t : ℝ} (i : Fin 6) {c : Space} {x : Total}
    (b : Integrable (fun y : Point => shellDensity (shell Q) U
      (WithLp.toLp 2 (t,y.1)) y.2) ((volume.restrict X).prod (volume.restrict K)))
    (rep : ∀ᵐ a : Space, ∀ᵐ p : Space, x (a+c,i,p) = U (WithLp.toLp 2 (t,a)) p) :
    (∫ y : Point, |shellDensity (shell Q) U (WithLp.toLp 2 (t,y.1)) y.2|
      ∂(volume.restrict X).prod (volume.restrict K)) ≤ ‖MomentumCut.tail 0 (Q+1) x‖ := by
  apply slot_estimate b c i
  filter_upwards [rep,Comparison.shifted c (MomentumCut.tail_ae 0 (Q+1) x)] with a v z
  filter_upwards [v,z i] with p e j
  rw [j,shellDensity,← e]
  by_cases g : Q+1 < ‖p‖
  · have d : (a+c,i,p) ∈ MomentumCut.outside 0 (Q+1) := by
      simpa [MomentumCut.outside] using g
    rw [indicator_of_mem d,abs_mul,abs_of_nonneg
      (show 0 ≤ shell Q p from Real.smoothTransition.nonneg _),Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
  have l : shell Q p = 0 := Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt g) 2))
  rw [l,mul_zero,abs_zero]
  exact norm_nonneg _


theorem window {Q T L J : ℝ} {U : Spacetime → Space → ℝ} {X : Set Space}
    {c : Space} {f : ℝ → Total} (i : Fin 6) (p : 0 ≤ T) (m : MeasurableSet X)
    (b : Integrable (Function.uncurry (shellDensity (shell Q) U)) (zone T X L))
    (rep : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ a : Space, ∀ᵐ u : Space,
      f t (a+c,i,u) = U (WithLp.toLp 2 (t,a)) u)
    (bound : ∀ t ∈ Icc 0 T, ‖MomentumCut.tail 0 (Q+1) (f t)‖ ≤ J) :
    (∫ z, |Function.uncurry (shellDensity (shell Q) U) z| ∂zone T X L) ≤ T * J := by
  let K := closedBall (0:Space) L
  let V (y : ℝ × Point) := shellDensity (shell Q) U (WithLp.toLp 2 (y.1,y.2.1)) y.2.2
  have mp := unpack_preserving T m (K:=K)
  rw [Column.Sheet.Coordinates.localZone,Measure.volume_eq_prod,← Measure.prod_restrict] at mp
  have j := (mp.integrable_comp_emb unpack.measurableEmbedding (g:=V)).mp b
  refine (mp.integral_comp unpack.measurableEmbedding (fun y => |V y|)).trans_le ?_
  rw [integral_prod _ j.abs]
  refine le_trans (integral_mono_ae j.abs.integral_prod_left (integrable_const J) ?_) ?_
  · filter_upwards [rep,j.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t a d e
    exact (slot_moment i d a).trans (bound _ (Ioc_subset_Icc_self e))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le p,sub_zero,smul_eq_mul]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

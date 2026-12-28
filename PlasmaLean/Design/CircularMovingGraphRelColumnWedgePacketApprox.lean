/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketMixedBound
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeLimit

/-! # Recovery of the exact corrected density from smooth incident fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}
variable {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem cutoff_limit : Tendsto Cone.cutoff atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall Cone.cutoff_pos⟩
  unfold Cone.cutoff
  simpa only [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)

def blurred (w : Discrepancy T L C m) (v : Family r α R) (n j : ℕ) : Cone.Box :=
  boxOf w (v.weight n (Cone.cutoff_pos j).le (Cone.cutoff_le j))

namespace Family
variable (v : Family r α R)

theorem test_limit (n : ℕ) (i : Fin 6) (z : Domain) :
    Tendsto (fun j => v.test n (Cone.cutoff j) i z) atTop (𝓝 (v.test n 0 i z)) := by
  by_cases p : 0 < α i
  · simp_rw [fun h => v.active n h p]
    exact ((v.setup i p).value_limit (Cone.cutoff n) (z.1,z.2.1 2) z.2.2).comp cutoff_limit
  · simp_rw [fun h => v.inactive n h p]
    exact tendsto_const_nhds

theorem gap_limit (w : Discrepancy T L C m) (n : ℕ) (t : ℝ) (x : Space) :
    Tendsto (fun j => gap (blurred w v n j) (t,x)) atTop
      (𝓝 (gap (corrected w v n) (t,x))) := by
  simp only [gap,blurred,corrected,val_eq,density]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine tendsto_integral_of_dominated_convergence (envelope L C)
    (fun j => (w.fiber (v.weight n (Cone.cutoff_pos j).le (Cone.cutoff_le j))
      i t x).aestronglyMeasurable) (envelope_integrable L C) ?_ ?_
  · intro j
    filter_upwards [show ∀ᵐ p : Space, p ≠ 0 by simp [ae_iff]] with p u
    exact w.majorant (v.weight n (Cone.cutoff_pos j).le (Cone.cutoff_le j)) i t x p u
  · exact ae_of_all _ fun p => (v.test_limit n i (t,x,p)).mul_const (phase T m i (t,x,p))

theorem sample_limit (w : Discrepancy T L C m) (n : ℕ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) (t : ℝ) :
    Tendsto (fun j => sample (blurred w v n j) ρ χ t) atTop
      (𝓝 (sample (corrected w v n) ρ χ t)) := by
  simp_rw [← fun f => (localized_integral c k f t).2]
  have u : Integrable (fun x => spatial ρ χ x * budget L C) :=
    ((spatial_smooth c k).continuous.integrable_of_hasCompactSupport
    (spatial_compact c k)).mul_const (budget L C)
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (localized_integral c k (blurred w v n j) t).1.aestronglyMeasurable) u ?_ ?_
  · intro j
    filter_upwards with x
    have l := (spatial_bound c k x).1
    have q : 0 ≤ gap (blurred w v n j) (t,x) := (blurred w v n j).nonneg _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg l q)]
    exact mul_le_mul_of_nonneg_left ((blurred w v n j).le _ _ _) l
  exact ae_of_all _ fun x => (v.gap_limit w n t x).const_mul _

theorem recovery (w : Discrepancy T L C m) (n : ℕ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) (a : TimeTest T θ ξ) :
    Tendsto (fun j => ∫ t in Icc 0 T, ξ t * sample (blurred w v n j) ρ χ t) atTop
      (𝓝 (∫ t in Icc 0 T, ξ t * sample (corrected w v n) ρ χ t)) := by
  let U := ∫ x, spatial ρ χ x * budget L C
  have b : IntegrableOn (fun t => ξ t * U) (Icc 0 T) :=
    (a.cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (a.cont.measurable.mul (sample_meas c k (blurred w v n j))).aestronglyMeasurable) b ?_ ?_
  · intro j
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (a.pos _) (sample_pos c k _ _))]
    refine mul_le_mul_of_nonneg_left ?_ (a.pos t)
    rw [← (localized_integral c k (blurred w v n j) t).2]
    exact integral_mono (localized_integral c k _ _).1
      (((spatial_smooth c k).continuous.integrable_of_hasCompactSupport
        (spatial_compact c k)).mul_const _) fun x =>
      mul_le_mul_of_nonneg_left ((blurred w v n j).le _ _ _) (spatial_bound c k x).1
  exact ae_of_all _ fun t => (v.sample_limit w n c k t).const_mul _

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

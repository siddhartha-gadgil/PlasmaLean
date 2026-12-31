/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLayer

/-! # The lifted gain cannot feed a smooth momentum tail from below -/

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

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

theorem reaction_out (a : Source q T ρ M N P G) (f : ℝ → Total)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (pr : P ≤ r) :
    ‖MomentumCut.tail 0 r (reaction a f t)‖ ≤
      (a.K + |ρ|) * ‖MomentumCut.tail 0 r (f t)‖ := by
  have l : LipschitzWith a.K (a.spatial t) :=
    RelFiber.lift_lip ENNReal.one_ne_top a.joint a.lip a.zero _
  have g : MomentumLocal P T a.spatial :=
    RelFiber.lift_momentum a.joint a.lip a.zero a.reach
  rw [Discrepancy.Comparison.reaction,map_sub,map_smul,add_mul]
  refine le_trans (norm_sub_le ..) (add_le_add (MomentumCut.tail_lip _ _ l (g t ht r pr) _) ?_)
  rw [norm_smul,Real.norm_eq_abs]

/-- The true local source, including loss, is bounded in the weighted L¹ norm
with the same Lipschitz constant as the unweighted source. -/
theorem reaction_moment (a : Source q T ρ M N P G) (f : ℝ → Total)
    {t : ℝ} (ht : t ∈ Icc 0 T) (b : 0 ≤ P) :
    moment P (reaction a f t) ≤ (a.K + |ρ|) * moment P (f t) :=
  moment_le b fun _ pr => reaction_out a f ht pr

theorem moment_int (P : ℝ) (x : Total) : Integrable (fun z => cut P z * ‖x z‖) ν := by
  refine (L1.integrable_coeFn x).norm.mono'
    ((cut_cont P).aestronglyMeasurable.mul (Lp.aestronglyMeasurable x).norm) ?_
  filter_upwards with z
  rw [norm_mul,norm_norm,Real.norm_of_nonneg (cut_mem P z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_mem P z).2

theorem moment_nonneg (P : ℝ) (x : Total) : 0 ≤ moment P x :=
  integral_nonneg fun z => mul_nonneg (cut_mem P z).1 (norm_nonneg _)

/-- A high-momentum estimate in the original L¹ tail convention. -/
theorem hard_le (b : 0 ≤ P) (x : Total) :
    ‖MomentumCut.tail 0 (P+1) x‖ ≤ moment P x := by
  rw [L1.norm_eq_integral_norm]
  apply integral_mono_ae (L1.integrable_coeFn _).norm (moment_int P x)
  filter_upwards [MomentumCut.tail_ae 0 (P+1) x] with z hz
  rw [hz]
  by_cases e : z ∈ MomentumCut.outside 0 (P+1)
  · rw [indicator_of_mem e,cut,shape_one b (le_of_lt (by simpa [MomentumCut.outside] using e)),one_mul]
  rw [indicator_of_notMem e,norm_zero]
  exact mul_nonneg (cut_mem P z).1 (norm_nonneg _)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

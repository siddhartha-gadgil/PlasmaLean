/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialEnergy

/-! # The weak sheet pairing of a smoothed magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

variable {ψ : Space → ℝ}

/-- Radial mean value with the convolution written against a scalar test. -/
theorem mean (p : 0 < r) {y : Space} (c : Continuous ψ)
    (h : HarmonicOnNhd ψ (ball y r)) : (∫ x, ψ x * Mollifier.density r (x-y)) = ψ y := by
  have v : frame 0 ≠ 0 := frame.orthonormal.ne_zero _
  let Z := ContinuousLinearMap.toSpanSingleton ℝ (frame 0)
  have m : LocallyIntegrable (Z ∘ ψ) volume := (Z.continuous.comp c).locallyIntegrable
  have a := harmonic_mean (x:=y) p m (fun x hx => (h x hx).comp_CLM Z)
  apply smul_left_injective ℝ v
  change (∫ x, ψ x * Mollifier.density r (x-y)) • frame 0 = (Z ∘ ψ) y
  rw [← a,smoothField,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with x
  have i : Mollifier.density r (y-x) = Mollifier.density r (x-y) := by
    rw [← neg_sub x y]
    exact (Mollifier.kernel p).even _
  rw [i,mul_comm,mul_smul]
  rfl

/-- Smearing the sheet current leaves a test unchanged whenever it is
harmonic throughout the thickened sheets. -/
theorem sheet_mean (u : Traces v) (p : 0 < r) (s : Continuous ψ) (k : HasCompactSupport ψ)
    (h : HarmonicOnNhd ψ (cthickening r (outsideRegion v))) (e : Space) :
    (∫ x, ψ x * ⟪e,sheetCurrent r (sheets v) u.weight x⟫) =
      ∫ y, ψ y * ⟪e,u.weight y⟫ ∂sheets v := by
  obtain ⟨C,b⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support (Mollifier.compact p)
  let F := fun x y => ψ x * Mollifier.density r (x-y) * ⟪e,u.weight y⟫
  have it : Integrable (Function.uncurry F) (volume.prod (sheets v)) := by
    have i := (s.integrable_of_hasCompactSupport (μ:=volume) k).mul_prod (u.integrable.const_inner (𝕜:=ℝ) e)
    have m : Continuous (fun z : Space × Space => Mollifier.density r (z.1-z.2)) :=
      (Mollifier.smooth r).continuous.comp (continuous_fst.sub continuous_snd)
    refine (i.bdd_mul m.aestronglyMeasurable (Eventually.of_forall fun z => b _)).congr ?_
    filter_upwards with z
    dsimp only [Function.uncurry,F]
    ring
  have a : ∀ x, ψ x * ⟪e,sheetCurrent r (sheets v) u.weight x⟫ = ∫ y, F x y ∂sheets v := by
    intro x
    have j : Integrable (fun y => Mollifier.density r (x-y) • u.weight y) (sheets v) :=
      u.integrable.bdd_smul C ((Mollifier.smooth r).continuous.comp (continuous_const.sub
        continuous_id)).aestronglyMeasurable (Eventually.of_forall fun _ => b _)
    rw [sheetCurrent,← integral_inner j,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [real_inner_smul_right,← mul_assoc]
  simp_rw [a]
  rw [integral_integral_swap it]
  refine integral_congr_ae (u.contained.mono fun y hy => ?_)
  have sub : ball y r ⊆ cthickening r (outsideRegion v) := by
    rw [← cthickening_closure]
    exact (ball_subset_thickening hy r).trans (thickening_subset_cthickening _ _)
  dsimp only [F]
  rw [integral_mul_const,mean p s (h.mono sub)]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

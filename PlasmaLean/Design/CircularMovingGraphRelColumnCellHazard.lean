/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPrimitive

/-! # Smooth cumulative survival from bounded time-dependent fuel fractions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column

namespace Fuel

variable {ν : Measure Space} [IsFiniteMeasure ν] {v : ℝ → Space → ℝ}
  {k : Space × Space → ℝ}

/-- Integrated reaction rate at fixed incident momentum against the surviving
population of the other species. -/
def rate (ν : Measure Space) (k : Space × Space → ℝ) (v : ℝ → Space → ℝ)
    (x : Space) (s : ℝ) : ℝ := ∫ y, v s y • k (x,y) ∂ν

theorem rate_cont (ν : Measure Space) [IsFiniteMeasure ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Space × Space → E} {C : ℝ} (ck : Continuous K) (bk : ∀ p, ‖K p‖ ≤ C)
    (cv : ∀ y, Continuous (fun t => v t y)) (mv : ∀ t, Measurable (v t))
    (bv : ∀ t y, ‖v t y‖ ≤ 1) :
    Continuous (fun p : Space × ℝ => ∫ y, v p.2 y • K (p.1,y) ∂ν) := by
  apply continuous_of_dominated (bound:=fun _ => C)
  · exact fun p => (mv _).aestronglyMeasurable.smul
      ((ck.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · intro p
    exact ae_of_all _ fun y =>
      (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (bv _ _)).trans (bk _))
  · exact integrable_const _
  · exact ae_of_all _ fun y =>
      ((cv y).comp continuous_snd).smul (ck.comp (continuous_fst.prodMk continuous_const))

theorem smooth (ν : Measure Space) [IsFiniteMeasure ν]
    (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k)
    (cv : ∀ y, Continuous (fun t => v t y)) (mv : ∀ t, Measurable (v t))
    (bv : ∀ t y, ‖v t y‖ ≤ 1) :
    ContDiff ℝ 1 (fun p : ℝ × Space => ∫ s in (0:ℝ)..p.1, rate ν k v p.2 s) := by
  let A := ContinuousLinearMap.inl ℝ Space Space
  let K (p : Space × Space) := (fderiv ℝ k p).comp A
  have ck := sk.continuous_fderiv one_ne_zero
  have cK : Continuous K := ck.clm_comp continuous_const
  obtain ⟨C,bc⟩ := pk.exists_bound_of_continuous sk.continuous
  obtain ⟨D,bd⟩ := (pk.fderiv ℝ).exists_bound_of_continuous ck
  have bK (p : Space × Space) : ‖K p‖ ≤ D * ‖A‖ :=
    ((fderiv ℝ k p).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (bd p) (norm_nonneg _))
  have derivAt (t : ℝ) (x : Space) : HasFDerivAt (fun z => rate ν k v z t)
      (∫ y, v t y • K (x,y) ∂ν) x := by
    have mk (x : Space) : AEStronglyMeasurable (fun y => v t y • k (x,y)) ν :=
      (mv t).aestronglyMeasurable.smul
        (sk.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun z y => v t y • k (z,y)) (F':=fun z y => v t y • K (z,y))
      (bound:=fun _ => D * ‖A‖) univ_mem (Eventually.of_forall mk)
    · exact Integrable.of_bound (mk x) C (ae_of_all _ fun y =>
        (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (bv _ _)).trans (bc _)))
    · exact (mv t).aestronglyMeasurable.smul
        (cK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact ae_of_all _ fun y z _ =>
        (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (bv _ _)).trans (bK _))
    · exact integrable_const _
    · exact ae_of_all _ fun y z _ =>
        (((sk.differentiable one_ne_zero (z,y)).hasFDerivAt).comp z
          (hasFDerivAt_prodMk_left z y)).const_smul (v t y)
  refine cumulative_smooth (F:=rate ν k v) (rate_cont ν sk.continuous bc cv mv bv)
    (fun t x => (derivAt t x).differentiableAt) ?_
  simp only [(derivAt _ _).fderiv]
  exact rate_cont ν cK bK cv mv bv

end Fuel

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

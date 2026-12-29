/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSurfaceArea
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundSmooth
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineWall

/-! # Mollifying the magnetic correction with exact Maxwell derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
namespace Mollifier
variable {I O : Set Space} {x : Space} {r R M : ℝ}
  {Y V : Space → Space} {μ : Measure Space}

def kernel (p : 0 < r) : MaxwellGroup.Kernel where
  f := density r
  smooth := smooth r
  compact := compact p
  even := fun x => by simp [density,height]

def smoothField (r : ℝ) (Y : Space → Space) (x : Space) :=
  ∫ y, density r (x-y) • Y y

theorem smooth_field (p : 0 < r) (m : LocallyIntegrable Y volume) :
    ContDiff ℝ ∞ (smoothField r Y) :=
  (compact p).contDiff_convolution_right RelBackground.multiply m (smooth r)

theorem div_field (p : 0 < r) (m : LocallyIntegrable Y volume)
    (z : Stress.WeakSolenoidal univ Y) (x : Space) :
    fieldDiv (smoothField r Y) x = 0 := by
  have f : ContDiff ℝ 1 (fun y => density r (x-y)) :=
    ((smooth r).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have k : HasCompactSupport (fun y => density r (x-y)) :=
    (compact p).comp_homeomorph (Homeomorph.subLeft x)
  exact (div_convolution (kernel p) m x).trans
    ((congrArg Neg.neg (z _ f k (subset_univ _)).2).trans neg_zero)

def Ampere (Y : Space → Space) (μ : Measure Space) (V : Space → Space) : Prop :=
  ∀ (ψ : Space → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ e : Space,
    ∫ x, fderiv ℝ ψ x (cross e (Y x)) = ∫ x, ψ x * ⟪e,V x⟫ ∂μ

theorem curl_field (p : 0 < r) (m : LocallyIntegrable Y volume)
    (a : Ampere Y μ V) (d : Integrable V μ) (x : Space) :
    fieldCurl (smoothField r Y) x = sheetCurrent r μ V x := by
  let k := kernel p
  have f : ContDiff ℝ 1 (fun y => density r (x-y)) :=
    ((smooth r).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have b : HasCompactSupport (fun y => density r (x-y)) :=
    (compact p).comp_homeomorph (Homeomorph.subLeft x)
  apply ext_inner_left ℝ
  intro e
  have i : (fun y => cross e (smoothField r Y y)) =
      smoothField r (crossBilinear e ∘ Y) := by
    funext u
    change crossBilinear e (∫ y, density r (u-y) • Y y) = _
    rw [← (crossBilinear e).integral_comp_comm
      (show Integrable (fun y => density r (u-y) • Y y) volume from
        (compact p).convolutionExists_right RelBackground.multiply m (smooth r).continuous u)]
    simp [smoothField]
  have t := div_cross_const _ x ((smooth_field p m).differentiable (by simp) x) e
  rw [i] at t
  have g := div_convolution k (local_action (crossBilinear e) m) x
  obtain ⟨C,j⟩ := f.continuous.bounded_above_of_compact_support b
  have v : Integrable (fun y => density r (x-y) • V y) μ :=
    d.bdd_smul C f.continuous.aestronglyMeasurable (Eventually.of_forall j)
  rw [sheetCurrent,← integral_inner v]
  apply (neg_injective (t.symm.trans g)).trans
  exact (a _ f b e).trans (integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [real_inner_smul_right]))

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

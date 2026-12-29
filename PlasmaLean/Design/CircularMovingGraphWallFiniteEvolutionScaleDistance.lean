/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleMagnetic

/-! # Dilation of the Hausdorff distance between material sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

include pl

theorem enlarge (D : Set Space) :
    Dilation.back L ⁻¹' D = (fun x : Space => L • x) '' D := by
  ext x
  refine ⟨fun hx => ⟨Dilation.back L x,hx,smul_inv_smul₀ pl.ne' _⟩,?_⟩
  rintro ⟨y,hy,rfl⟩
  simpa only [mem_preimage,Dilation.back,inv_smul_smul₀ pl.ne'] using hy

theorem gap_size (x : Space) (D : Set Space) :
    infEDist (L • x) ((fun y : Space => L • y) '' D) =
      ENNReal.ofReal L * infEDist x D := by
  have r (y : Space) : edist (L • x) (L • y) = ENNReal.ofReal L * edist x y := by
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_of_nonneg pl.le,ENNReal.ofReal_mul pl.le]
  have a := (ENNReal.ofReal_pos.mpr pl).ne'
  simp only [infEDist,iInf_image,r,ENNReal.mul_iInf_of_ne a ENNReal.ofReal_ne_top]

theorem hausdorff (D E : Set Space) :
    hausdorffDist (Dilation.back L ⁻¹' D) (Dilation.back L ⁻¹' E) =
      L * hausdorffDist D E := by
  have r : hausdorffEDist (Dilation.back L ⁻¹' D) (Dilation.back L ⁻¹' E) =
      ENNReal.ofReal L * hausdorffEDist D E := by
    simp only [enlarge pl,hausdorffEDist_def,iSup_image,gap_size pl,
      mul_max_of_nonneg _ _ (bot_le : 0 ≤ ENNReal.ofReal L),ENNReal.mul_iSup]
  rw [hausdorffDist,hausdorffDist,r,ENNReal.toReal_mul,ENNReal.toReal_ofReal pl.le]

theorem sheet (r z : ℝ → ℝ → ℝ) :
    range (torusMap (L • r) (L • z)) = Dilation.back L ⁻¹' range (torusMap r z) := by
  rw [torusMap_dilate,enlarge pl,← range_comp]
  rfl

theorem separation {c : Space}
    (h : hausdorffDist (R (L⁻¹*t) '' D) (R (L⁻¹*s) '' D) = |L⁻¹*t - L⁻¹*s| * ‖c‖) :
    hausdorffDist (path pl R t '' (Dilation.back L ⁻¹' D))
      (path pl R s '' (Dilation.back L ⁻¹' D)) = |t-s| * ‖c‖ := by
  rw [path_image,path_image,hausdorff pl,h,← mul_sub,abs_mul,abs_inv,abs_of_pos pl,
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ pl.ne',one_mul]

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

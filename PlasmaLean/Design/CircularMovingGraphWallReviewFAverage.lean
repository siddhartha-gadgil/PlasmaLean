/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFTranslate

/-! # A uniform L² estimate for nontranslation invariant commutators -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : Space → E} {w : Space → ℝ} {a : Space → F} {δ t : ℝ} {η : ℝ≥0∞}

/-- The error may be nonlinear in the spatial variable. Only its scalar
domination by local translation differences matters. -/
theorem average (m : MemLp u 2 volume) (c : Continuous w) (kw : HasCompactSupport w)
    (n : ∀ x, 0 ≤ w x) (ma : AEStronglyMeasurable a volume)
    (h : ∀ x, ‖a x‖ ≤ ∫ y, w y * ‖u (x-y) - u x‖)
    (k : ∀ y ∈ tsupport w, eLpNorm (fun x => u (x-y) - u x) 2 volume ≤ η) :
    eLpNorm a 2 volume ≤ ENNReal.ofReal (∫ y, w y) * η := by
  let f := fun x y => w y * ‖u (x-y) - u x‖
  have mf : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    have p := m.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)
    have q := m.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space)))
    exact (c.comp continuous_snd).aestronglyMeasurable.mul (p.sub q).norm
  refine (eLpNorm_mono (p:=2) (g := fun x => ∫ y, f x y) ma (fun x =>
    (h x).trans (Real.le_norm_self _))).trans ?_
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top mf
    (by norm_num) (by norm_num)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport kw)
    (ae_of_all _ n),← lintegral_mul_const η c.measurable.ennreal_ofReal]
  refine lintegral_mono ?_
  intro y
  let g := fun x => u (x-y) - u x
  have mg : AEStronglyMeasurable g volume :=
    (m.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub m.aestronglyMeasurable
  change eLpNorm (w y • fun x => ‖g x‖) 2 volume ≤ ENNReal.ofReal (w y) * η
  rw [eLpNorm_const_smul,eLpNorm_norm g mg,Real.eNorm_of_nonneg (n y)]
  by_cases h : y ∈ tsupport w
  · exact mul_le_mul_right (k y h) _
  simp [image_eq_zero_of_notMem_tsupport h]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

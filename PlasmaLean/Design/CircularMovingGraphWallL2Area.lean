/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Flux

/-! # Comparing physical and label L² spaces at a moved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

/-- Heights measured with the area element of the actual surface. -/
def SurfaceL2 (A : Map3) (f : Label) :=
  MemLp f 2 (cellMeasure.withDensity fun q => ENNReal.ofReal (faceJac A q))

theorem area_equiv (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    SurfaceL2 (movedPoint Ψ i) f ↔ Square f := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ne : angularCell.Nonempty := ⟨(0,0),⟨le_rfl,by positivity⟩,le_rfl,by positivity⟩
  have cont := (jacobian_smooth i c iv).continuous.continuousOn
    (s := angularCell)
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := cp.exists_isMinOn ne cont
    let r := ENNReal.ofReal (faceJac (movedPoint Ψ i) z)
    have lt : r ≠ 0 := (ENNReal.ofReal_pos.mpr (jacobian_pos i c iv z)).ne'
    have u : r • cellMeasure ≤
        cellMeasure.withDensity fun y => ENNReal.ofReal (faceJac (movedPoint Ψ i) y) := by
      rw [← withDensity_const]
      exact withDensity_mono (ae_cell.mono fun _ hq => ENNReal.ofReal_le_ofReal (hz hq))
    have m := (MemLp.mono_measure u h).smul_measure (ENNReal.inv_ne_top.mpr lt)
    rwa [smul_smul,ENNReal.inv_mul_cancel lt ENNReal.ofReal_ne_top,one_smul] at m
  intro h
  obtain ⟨z,_,hz⟩ := cp.exists_isMaxOn ne cont
  apply (h.smul_measure (ENNReal.ofReal_ne_top (r := faceJac (movedPoint Ψ i) z))).mono_measure
  rw [← withDensity_const]
  exact withDensity_mono (ae_cell.mono fun _ hq => ENNReal.ofReal_le_ofReal (hz hq))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

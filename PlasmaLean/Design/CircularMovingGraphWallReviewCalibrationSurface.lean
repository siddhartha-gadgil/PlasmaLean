/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationSlice

/-! # Curvature with a uniform cubic error at one corrected face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

def curve (Ψ : Space ≃ₜ Space) (i : CurvedFace) (g : Label) (F : Space → ℝ) :=
  ∫ p, factor Ψ i F p * g p ^ 2 ∂cellMeasure

theorem cubic_estimate {F : Space → ℝ} (a : Solid Ψ i P) (k : IsCompact (closure P))
    (b : Audit.Custom.Normal Ψ i) (l : ContDiff ℝ 2 F)
    (e : ∀ p, F (movedPoint Ψ i p) = 0) :
    ∃ η ∈ Ioo (0:ℝ) b.width, ∃ C > (0:ℝ),
      ∀ {g : Label} {t : ℝ}, Continuous g → i.Descends g →
      (∀ p, |g p| ≤ t) → t ≤ η →
      |shift P b g F - curve Ψ i g F| ≤ C*t * weightedRow i g g := by
  obtain ⟨d,pd,A,m,u⟩ := radial a.reg l e
  obtain ⟨r,pr,y⟩ := area_lower i
  let C := (A+1)/r
  have pc : 0 < C := by unfold C; positivity
  have j := b.pos
  have v : min d (b.width/2) < b.width :=
    (min_le_right _ _).trans_lt (half_lt_self j)
  refine ⟨_,⟨lt_min pd (half_pos j),v⟩,C,pc,?_⟩
  intro g t cg dg hg ht
  have c : Small b g := ⟨cg,dg,fun p => ((hg p).trans ht).trans_lt v⟩
  have gc := area_cont a.reg i l.continuous
  have it := signed_integrable cg gc
  have rt := cell_int ((factor_cont a.reg i l).mul (cg.pow 2))
  have wt : Integrable (fun p => i.area p*g p*g p) cellMeasure :=
    cell_int (((jac_cont i.toClockFace).mul cg).mul cg)
  erw [signed_change a k c l.continuous,curve,← integral_sub it rt,weightedRow,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (it.sub rt).abs
    (wt.const_mul (C*t)) ?_)
  filter_upwards [ae_cell] with p hp
  have sl := slice (gc.comp (continuous_id'.prodMk (continuous_const (y := p))))
    m (g p) (a := factor Ψ i F p) (fun r hr =>
      u p hp r (hr.trans ((hg p).trans (ht.trans (min_le_left _ _)))))
  have l₁ : A ≤ C*i.area p := by
    calc
      A ≤ A+1 := by linarith
      _ = C*r := (div_mul_cancel₀ _ pr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (y p hp) pc.le
  refine sl.trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul l₁ (hg p) (abs_nonneg _) (m.trans l₁)) (sq_nonneg _)).trans_eq (by ring)

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

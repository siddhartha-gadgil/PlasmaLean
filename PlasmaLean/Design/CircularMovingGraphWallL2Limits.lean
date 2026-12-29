/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Weight

/-! # Passage to the limit in surface integrals -/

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

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}

theorem truncate_mem (i : CurvedFace) (f : Label) (S : Finset FaceMode) :
    Square (truncate i f S) := mem (truncate_smooth _ _ _).continuous 2

theorem truncate_product (i : CurvedFace) (h : Square f) (c : Continuous g) :
    Tendsto (fun S => (mul_mem (truncate_mem i f S) c).toLp (fun q => truncate i f S q * g q))
      atTop (𝓝 ((mul_mem h c).toLp (fun q => f q * g q))) := by
  have cc : Continuous (fun q => g q / weight i q) :=
    c.div (weight_smooth i).continuous (fun q => (weight_pos i q).ne')
  obtain ⟨C,_,bd⟩ := bounded cc
  have w := weighted_square i h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := ((approx_limit w).const_mul (C^2)).sqrt
  rw [mul_zero,sqrt_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun S => ?_) lim
  apply Real.le_sqrt_of_sq_le
  rw [← MemLp.toLp_sub (mul_mem (truncate_mem i f S) c) (mul_mem h c),norm_sq,mass,mass,
    ← integral_const_mul]
  apply integral_mono_ae ((mul_mem (truncate_mem i f S) c).sub (mul_mem h c)).integrable_sq
    (((square_approx (weighted i f) S).sub w).integrable_sq.const_mul (C^2))
  filter_upwards [bd] with q hq
  have e : truncate i f S q * g q - f q * g q =
      g q / weight i q * (approx (weighted i f) S q - weighted i f q) := by
    have p := (weight_pos i q).ne'
    rw [truncate,show weighted i f q = f q * weight i q from rfl]
    field_simp
  simp only [Pi.sub_apply,e,mul_pow]
  rw [Real.norm_eq_abs] at hq
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hq).1 (abs_le.mp hq).2) (sq_nonneg _)

theorem truncate_tendsto (i : CurvedFace) (h : Square f) :
    Tendsto (fun S => (truncate_mem i f S).toLp (truncate i f S))
      atTop (𝓝 (h.toLp f)) := by
  simpa only [mul_one] using truncate_product i h (continuous_const (y:=(1:ℝ)))

theorem row_tendsto (i : CurvedFace) (h : Square f) :
    Tendsto (fun S => weightedRow i (truncate i f S) (truncate i f S))
      atTop (𝓝 (weightedRow i f f)) := by
  have c : Continuous i.area := jac_cont i.toClockFace
  have a := (truncate_product i h c).inner (𝕜 := ℝ) (truncate_tendsto i h)
  simpa only [pairing,weightedRow,mul_comm (f _) (i.area _),
    mul_comm (truncate i f _ _) (i.area _)] using a

theorem test_tendsto (i : CurvedFace) (h : Square f) (c : Continuous g) :
    Tendsto (fun S => ∫ q, truncate i f S q * g q ∂cellMeasure) atTop
      (𝓝 (∫ q, f q * g q ∂cellMeasure)) := by
  simpa only [pairing] using (truncate_tendsto i h).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := (mem c 2).toLp g))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

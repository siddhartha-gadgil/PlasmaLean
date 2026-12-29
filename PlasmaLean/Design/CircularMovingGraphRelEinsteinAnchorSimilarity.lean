/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorInvariant

/-! # A dilation-independent test on the physical return surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open Bath.Burn.Rel
open Bath.Burn.Rel.Mild.Pulse.Spatial (magneticUnit)

variable {t m M β x y D C r N f L j : ℝ} {S T : MetricSheet t m M β}
    {R Z : ℝ → ℝ → ℝ} {B : Map3}

/-- The pressure test expressed entirely on the undilated torus and the
physical magnetic amplitude. Uniform dilation j is arbitrary. -/
theorem similarity (i : EmbeddedTorus R Z)
    (h : S.PreparedPair T D C r N f x y)
    (eq : S.g = induced (j • torusMap R Z) B) (pj : 0 < j)
    (jump : L^2*t = 28.8) (z : Plane) :
    4.6656e26*(R z.1 z.2)^2 ≤
      (‖L • B z‖^2+57.6)*‖fderiv ℝ (torusMap R Z) z (1,0)‖^2 := by
  have pt : 0 < t := pos_of_mul_pos_right (by rw [jump]; norm_num : 0 < L^2*t) (sq_nonneg L)
  have dk := i.contDiff_torusMap.differentiable (by norm_num)
  have imm (p) : Function.Injective (fderiv ℝ (j • torusMap R Z) p) := by
    rw [fderiv_const_smul (dk p)]
    exact (smul_right_injective Space pj.ne').comp (i.immersion p)
  obtain ⟨s,bd⟩ := aspect imm h eq pt z
  rw [fderiv_const_smul (dk z)] at bd
  change 1.62e25*t*‖j • fderiv ℝ (torusMap R Z) z (s,1)‖^2 ≤
    _ * ‖j • fderiv ℝ (torusMap R Z) z (1,0)‖^2 at bd
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pj,mul_pow,mul_pow] at bd
  let A := ‖fderiv ℝ (torusMap R Z) z (1,0)‖
  let W := ‖fderiv ℝ (torusMap R Z) z (s,1)‖
  have take : 1.62e25*t*W^2 ≤ (‖B z‖^2+2*t)*A^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pj)
    unfold A W
    linarith only [bd]
  have lower : (R z.1 z.2)^2 ≤ W^2 := by
    simpa only [mul_one,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Conduction.azimuthal_speed i z (s,1)) 2
  have less := (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 1.62e25*t)).trans take
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change _ ≤ _ * A^2
  linarith only [mul_le_mul_of_nonneg_left less (sq_nonneg L),
    congrArg (fun a : ℝ => a * A^2) jump,congrArg (fun a : ℝ => a * (R z.1 z.2)^2) jump]

/-- Under a 5300 tesla bound on this surface, the old analytic plan
requires an extreme local ratio at every point. This does not assume
that an axis-tube measurement applies at the outer wall. -/
theorem distortion (i : EmbeddedTorus R Z)
    (h : S.PreparedPair T D C r N f x y)
    (eq : S.g = induced (j • torusMap R Z) B) (pj : 0 < j)
    (jump : L^2*t = 28.8) (z : Plane)
    (cap : magneticUnit Gyro.epsVac * ‖L • B z‖ ≤ 5300) :
    5.7e8*|R z.1 z.2| ≤ ‖fderiv ℝ (torusMap R Z) z (1,0)‖ := by
  have bound : ‖L • B z‖ ≤ 37858 := by
    linarith only [cap,mul_le_mul_of_nonneg_right Conduction.magnetic_scale.le (norm_nonneg (L • B z))]
  have a : ‖L • B z‖^2+57.6 ≤ 1.434e9 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) bound 2]
  have b := (similarity i h eq pj jump z).trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs]
  linarith only [b,sq_nonneg (R z.1 z.2)]


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTrace

/-! # Continuity of each actual weighted angular Fourier coefficient -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

open scoped ComplexConjugate

def weight (i : CurvedFace) (k : FaceMode) (z : Plane) :=
  ((i.area z * i.speed z : ℝ) : ℂ) * conj (faceWave k z)

theorem weight_cont (i : CurvedFace) (k : FaceMode) : Continuous (weight i k) := by
  have g := (jac_cont i.toClockFace).mul i.an.continuous
  exact (Complex.continuous_ofReal.comp g).mul
    ((faceWave_smooth k (n:=1)).continuous.star)

theorem complex_mem {f : Plane → ℂ} (h : Continuous f) :
    MemLp f 2 cellMeasure :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    (cell_integrable (h.norm.pow 2))

theorem weighted_coeff (i : CurvedFace) {f : Label} (h : MemLp f 2 cellMeasure)
    (k : FaceMode) :
    WallLinear.coefficients i f k = √(R k 0) • (((2*(π:ℂ))⁻¹)^2 *
      ∫ z, (f z : ℂ) * weight i k z ∂cellMeasure) := by
  have b : Integrable (fun z => (f z : ℂ) * weight i k z) cellMeasure :=
    h.ofReal.integrable_mul (complex_mem (weight_cont i k))
  have z : (fun z => ((areaSpeed i f z):ℂ) * conj (faceWave k z)) =
      (fun z => (f z:ℂ) * weight i k z) := by
    funext y
    simp [areaSpeed,weight]
    ring
  rw [WallLinear.coefficients,loadCoeff,z]
  simp only [faceMean,intervalIntegral.integral_of_le two_pi_pos.le]
  congr 2
  exact (integral_prod _ b).symm

theorem bilinear {f : Plane → ℂ} (c : Continuous f) (h : Surface) :
    (∫ z, (h z : ℂ) * f z ∂cellMeasure) =
      (⟪h,surface c.re⟫:ℂ) + (⟪h,surface c.im⟫:ℂ) * Complex.I := by
  have b : Integrable (fun z => (h z : ℂ) * f z) cellMeasure :=
    (Lp.memLp h).ofReal.integrable_mul (complex_mem c)
  rw [L2.inner_def,L2.inner_def]
  rw [← Complex.re_add_im (∫ z, (h z : ℂ) * f z ∂cellMeasure)]
  have re := Complex.reCLM.integral_comp_comm b
  have im := Complex.imCLM.integral_comp_comm b
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at re im
  rw [← re,← im]
  suffices (∫ z, ((h z : ℂ) * f z).re ∂cellMeasure) = (∫ z, ⟪h z,surface c.re z⟫ ∂cellMeasure) ∧
      (∫ z, ((h z : ℂ) * f z).im ∂cellMeasure) = (∫ z, ⟪h z,surface c.im z⟫ ∂cellMeasure) by
    rw [this.1,this.2]
  constructor
  · apply integral_congr_ae
    filter_upwards [(surface_mem c.re).coeFn_toLp] with z hz
    change surface c.re z = _ at hz
    rw [hz,Real.inner_apply]
    simp [mul_comm]
  apply integral_congr_ae
  filter_upwards [(surface_mem c.im).coeFn_toLp] with z hz
  change surface c.im z = _ at hz
  rw [hz,Real.inner_apply]
  simp [mul_comm]

theorem mode_cont (i : CurvedFace) (k : FaceMode) :
    Continuous (fun f : Surface => WallLinear.coefficients i f k) := by
  simp_rw [fun f : Surface => weighted_coeff i (Lp.memLp f) k,bilinear (weight_cont i k)]
  fun_prop

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

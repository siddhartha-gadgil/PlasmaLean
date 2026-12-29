/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyRadius
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyStress

/-! # The adiabatic defect of a local dilation with arbitrary acceleration -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Jump

variable {r μ p ρ γ t : ℝ} {P : ℝ → Space ≃ₜ Space} {D Ω : Set Space}
    {V X B : Space → Space} {c x : Space}


/-- Difference of the thermal and magnetic multipliers in Piola coordinates. -/
def defect (r γ : ℝ) := r^2 * ((r⁻¹ ^ 3)^γ - r⁻¹ ^ 4)

theorem defect_eq_zero (pr : 0 < r) (n : r ≠ 1) :
    defect r γ = 0 ↔ γ = (4:ℝ)/3 := by
  have b := inv_pos.mpr pr
  have x : r⁻¹ ^ 3 ≠ 1 := by
    intro e
    apply n
    apply inv_eq_one.mp
    exact (pow_left_inj₀ b.le zero_le_one (by decide : 3 ≠ 0)).mp (e.trans (one_pow 3).symm)
  rw [defect,mul_eq_zero,or_iff_right (pow_ne_zero _ pr.ne'),sub_eq_zero,
    ← pressure_scale pr,Real.rpow_right_inj (pow_pos b _) x]

theorem contraction (pr : 0 < r) (b : Space) (p γ : ℝ) (A : Space →L[ℝ] Space) :
    r^3 * contract (cauchy (r⁻¹ ^ 2 • b) (p * (r⁻¹ ^ 3)^γ))
      (A.comp (r • ContinuousLinearMap.id ℝ Space).inverse) =
      r⁻¹ ^ 2 * contract (cauchy b p) A - p * defect r γ * divOp A := by
  rw [← scaled_contraction pr,inverse_stretch pr,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id,contract_cauchy,contract_cauchy,← trace_eq_div,← trace_eq_div,
    map_smul,map_smul,smul_eq_mul,defect]
  field_simp
  ring

theorem pressure (pr : 0 < r) (h : ⇑(P t) =ᶠ[𝓝 x] fun y => r • y + c)
    (B V : Space → Space) (μ p γ : ℝ) :
    contract (piolaAt B P μ p γ t x) (fderiv ℝ V x) =
      r⁻¹ ^ 2 * first V B (μ*p) x - (μ*p * defect r γ) * fieldDiv V x := by
  have f : Material.F P t x = r • ContinuousLinearMap.id ℝ Space := by
    rw [Material.F,h.fderiv_eq]
    exact (((hasFDerivAt_id x).const_smul r).add_const c).fderiv
  have j : (Material.F P t x).det = r^3 := by
    rw [f]
    change LinearMap.det (r • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [Space]
  have g : 0 < J P t x := by rw [J,j]; exact pow_pos pr _
  rw [piolaAt,contract_piola,stress_image g,Real.rpow_neg g.le,← Real.inv_rpow g.le,J,j,f]
  change r^3 * contract (cauchy ((r^3)⁻¹ • r • B x) (μ*p * ((r^3)⁻¹)^γ)) _ = _
  rw [smul_smul,show (r^3)⁻¹ * r = r⁻¹ ^ 2 by field_simp,← inv_pow,contraction pr,
    contract_first,fieldDiv]

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCore
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyChart

/-! # Scaling of the Piola stress at the four-thirds adiabatic exponent -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem pressure_scale {r : ℝ} (pr : 0 < r) :
    (r⁻¹ ^ 3) ^ ((4:ℝ)/3) = r⁻¹ ^ 4 := by
  rw [← Real.rpow_natCast_mul (inv_pos.mpr pr).le 3,show (↑(3:ℕ) : ℝ) * (4/3) =
    ↑(4:ℕ) by norm_num,Real.rpow_natCast]

theorem inverse_stretch {r : ℝ} (pr : 0 < r) :
    (r • ContinuousLinearMap.id ℝ Space).inverse = r⁻¹ • ContinuousLinearMap.id ℝ Space := by
  apply ContinuousLinearMap.inverse_eq
  · ext1 x
    exact smul_inv_smul₀ pr.ne' x
  ext1 x
  exact inv_smul_smul₀ pr.ne' x

theorem scaled_contraction {r : ℝ} (pr : 0 < r) (b : Space) (p : ℝ)
    (A : Space →L[ℝ] Space) :
    r^3 * contract (cauchy (r⁻¹ ^ 2 • b) (p * r⁻¹ ^ 4))
      (A.comp (r • ContinuousLinearMap.id ℝ Space).inverse) =
    r⁻¹ ^ 2 * contract (cauchy b p) A := by
  rw [inverse_stretch pr,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,
    contract_cauchy,contract_cauchy,← trace_eq_div,← trace_eq_div,map_smul,map_smul,smul_eq_mul,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  rw [show (r⁻¹ • A) b = r⁻¹ • A b from rfl,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
  field_simp

theorem Slice.inner_work (h : Slice φ k P t) (d : Continuous φ) {x : Space}
    (hx : 25/32 < φ x) (B V : Space → Space) (μ p ρ : ℝ) :
    piolaWork B P μ p ρ (4/3) t V x = (a k t)⁻¹ ^ 2 * first V B (μ*p) x := by
  rw [piolaWork,piolaAt,contract_piola,stressAt,h.high_density d hx,h.high_flux d hx,
    pressure_scale h.scale,(h.high _ hx).2,inner_zero_right,mul_zero,add_zero,
    show (Material.F P t x).det = (a k t)^3 from h.high_J d hx,h.high_F d hx,
    scaled_contraction h.scale,contract_first]

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

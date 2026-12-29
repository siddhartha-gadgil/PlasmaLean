/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyStress

/-! # A virtual velocity with the correct weights at both contacts -/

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

def multiplier (φ : Space → ℝ) (r : ℝ) (x : Space) :=
  1 + Real.smoothTransition (3*φ x - 1) * (r⁻¹^2-1)

def adjust (φ : Space → ℝ) (r : ℝ) (V : Space → Space) := multiplier φ r • V

theorem multiplier_smooth (d : Cut φ D E) (r : ℝ) :
    ContDiff ℝ 1 (multiplier φ r) := by
  have q : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n:=1)
  exact contDiff_const.add ((q.comp ((contDiff_const.mul
    (d.smooth.of_le (by norm_num))).sub contDiff_const)).mul contDiff_const)

theorem high {x : Space} (hx : 25/32 < φ x) (r : ℝ) :
    multiplier φ r x = r⁻¹^2 := by
  rw [multiplier,Real.smoothTransition.one_of_one_le (by linarith),one_mul]
  ring

theorem low {x : Space} (hx : φ x < 7/32) (r : ℝ) :
    multiplier φ r x = 1 := by
  rw [multiplier,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]

theorem first_weight {x : Space} {r c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, multiplier φ r y = c) (B V : Space → Space) (p : ℝ) :
    first (adjust φ r V) B p x = c * first V B p x := by
  have e : adjust φ r V =ᶠ[𝓝 x] c • V := by
    filter_upwards [h] with y hy
    change multiplier φ r y • V y = c • V y
    rw [hy]
  rw [← contract_first,← contract_first,e.fderiv_eq,fderiv_const_smul_field,
    Pi.smul_apply,Material.contract,Material.contract,ContinuousLinearMap.comp_smul,map_smul,smul_eq_mul]

theorem adjust_support (φ : Space → ℝ) (r : ℝ) (X : Space → Space) :
    tsupport (adjust φ r X) ⊆ tsupport X := by
  apply closure_mono
  intro x hx m
  apply hx
  change multiplier φ r x • X x = 0
  rw [show X x = 0 from m,smul_zero]

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

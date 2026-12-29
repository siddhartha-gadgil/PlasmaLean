/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformSolution

/-! # Both signs of compression occur at a translating launch -/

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

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

def fraction (φ : Space → ℝ) (x : Space) := Real.smoothTransition (3*φ x-1)

theorem Cut.fraction_smooth (d : Cut φ D E) : ContDiff ℝ ∞ (fraction φ) := by
  have a : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  exact a.comp (((contDiff_const.mul d.smooth).sub contDiff_const))

theorem Cut.fraction_one (d : Cut φ D E) (hx : x ∈ closure D) : fraction φ x = 1 := by
  have a : φ x = 1 := d.core hx
  exact Real.smoothTransition.one_of_one_le (by rw [a]; norm_num)

theorem fraction_zero (hx : x ∉ tsupport φ) : fraction φ x = 0 := by
  have a := image_eq_zero_of_notMem_tsupport hx
  exact Real.smoothTransition.zero_of_nonpos (by rw [a]; norm_num)

theorem Cut.div_ramp (d : Cut φ D E) :
    fieldDiv (ramp φ c) x = fderiv ℝ (fraction φ) x c := by
  change fieldDiv (fun y => fraction φ y • c) x = _
  rw [fieldDiv_smul (d.fraction_smooth.differentiable (by simp) x)
    (differentiableAt_const c)]
  simp [QSRank.along,fieldDiv,divOp]

/-- Nonzero divergence forces the point into the open part of the
transition. In particular the velocity there is nonzero. -/
theorem Cut.where_div (d : Cut φ D E) (a : fieldDiv (ramp φ c) x ≠ 0) :
    x ∈ E \ closure D ∧ ramp φ c x ≠ 0 := by
  rw [d.div_ramp] at a
  have n : c ≠ 0 := by rintro rfl; exact a (map_zero _)
  have i : fraction φ x ≠ 0 := by
    intro z
    have m : IsMinOn (fraction φ) univ x :=
      fun y _ => z.le.trans (Real.smoothTransition.nonneg _)
    exact a (by rw [(m.isLocalMin univ_mem).fderiv_eq_zero]; rfl)
  have j : fraction φ x ≠ 1 := by
    intro z
    have m : IsMaxOn (fraction φ) univ x :=
      fun y _ => (Real.smoothTransition.le_one _).trans z.ge
    exact a (by rw [(m.isLocalMax univ_mem).fderiv_eq_zero]; rfl)
  have k : x ∈ tsupport φ := by
    by_contra hx
    exact i (fraction_zero hx)
  exact ⟨⟨d.shell k,fun m => j (d.fraction_one m)⟩,smul_ne_zero i n⟩

theorem Cut.line (d : Cut φ D E) (x c : Space) (t : ℝ) :
    HasDerivAt (fun z : ℝ => fraction φ (x + z • c))
      (fieldDiv (ramp φ c) (x + t • c)) t := by
  have k : HasDerivAt (fun z : ℝ => x + z • c) c t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const c).const_add x
  rw [d.div_ramp]
  exact (d.fraction_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t k

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

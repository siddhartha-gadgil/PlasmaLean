/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphOUKickDrop
public import PlasmaLean.Design.CircularMovingGraphBathCurrent
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sharp dissipative control of the local incoming particle current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Every translated equilibrium attains the dissipation bound. -/
theorem ouKick_sharp {θ r : ℝ} (pθ : 0 < θ) (hr : r^2 ≤ 1) (a : E) :
    let ν := multivariateGaussian a (θ • 1)
    (1-r^2)/(2*θ)*‖∫ y, y ∂ν‖^2 =
      (maxwellKL θ ν).toReal - (maxwellKL θ (ouKick θ r ν)).toReal := by
  dsimp only [maxwellKL]
  rw [ouKick_gaussian pθ hr,integral_id_multivariateGaussian,
    TauCeti.klDiv_multivariateGaussian _ _ pθ,TauCeti.klDiv_multivariateGaussian _ _ pθ,
    sub_zero,sub_zero,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- Local entropy drop per unit physical volume for density n and conditional
velocity distribution ν. -/
def kickDissipation (θ r n : ℝ) (ν : Measure E) : ℝ :=
  n * ((maxwellKL θ ν).toReal - (maxwellKL θ (ouKick θ r ν)).toReal)

/-- In the form used by the cutoff current estimate, including vacuum (n = 0). -/
theorem ouKick_current {θ r n : ℝ} (pθ : 0 < θ) (hr : r^2 < 1) (pn : 0 ≤ n)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (fin : maxwellKL θ ν ≠ ⊤) (g : E) :
    0 ≤ kickDissipation θ r n ν ∧
    ⟪g, n • ∫ y, y ∂ν⟫^2 ≤ ‖g‖^2 * n *
      ((2*θ)/(1-r^2) * kickDissipation θ r n ν) := by
  have h := (ouKick_drop_real pθ hr.le ν hν fin).2
  have z : 0 < 1-r^2 := sub_pos.mpr hr
  unfold kickDissipation
  refine ⟨mul_nonneg pn (le_trans (by positivity) h),?_⟩
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pn]
  have b := mul_le_mul_of_nonneg_left h
    (show 0 ≤ ‖g‖^2 * n * ((2*θ)/(1-r^2)) * n by positivity)
  convert b using 1
  · field_simp
  · ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

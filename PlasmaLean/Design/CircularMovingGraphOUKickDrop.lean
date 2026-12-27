/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphOUKick
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Entropy dissipated by an Ornstein–Uhlenbeck kick -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory ProbabilityTheory InformationTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Relative entropy with respect to the stationary Maxwellian of variance θ. -/
def maxwellKL (θ : ℝ) (ν : Measure E) :=
  klDiv ν (multivariateGaussian (0 : E) (θ • 1))

/-- The drop controls the full incoming mean, including laws of infinite
relative entropy. The comparison uses data processing between the actual
law and the Maxwellian centred at its mean. -/
theorem ouKick_drop {θ r : ℝ} (pθ : 0 < θ) (hr : r^2 ≤ 1)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    maxwellKL θ (ouKick θ r ν) +
      ENNReal.ofReal ((1-r^2)/(2*θ)*‖∫ y, y ∂ν‖^2) ≤ maxwellKL θ ν := by
  obtain ⟨hi,hm⟩ := ouKick_mean θ r ν hν
  unfold maxwellKL
  rw [TauCeti.klDiv_multivariateGaussian_eq_add ν hν 0 pθ,
    TauCeti.klDiv_multivariateGaussian_eq_add _ hi 0 pθ,hm,
    ← ouKick_gaussian pθ hr,add_assoc,zero_sub,norm_neg,zero_sub,norm_neg]
  apply add_le_add (ouKick_kl _ _ _ _)
  rw [← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity)) (sq_nonneg _)),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Finite input entropy supplies both finite output entropy and a
real-valued lower bound for the dissipation. -/
theorem ouKick_drop_real {θ r : ℝ} (pθ : 0 < θ) (hr : r^2 ≤ 1)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (fin : maxwellKL θ ν ≠ ⊤) :
    maxwellKL θ (ouKick θ r ν) ≠ ⊤ ∧
      (1-r^2)/(2*θ)*‖∫ y, y ∂ν‖^2 ≤
        (maxwellKL θ ν).toReal - (maxwellKL θ (ouKick θ r ν)).toReal := by
  have h := ouKick_drop pθ hr ν hν
  have f : maxwellKL θ (ouKick θ r ν) ≠ ⊤ :=
    ((le_self_add.trans h).trans_lt (lt_top_iff_ne_top.mpr fin)).ne
  have a := ENNReal.toReal_mono fin h
  rw [ENNReal.toReal_add f ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity)) (sq_nonneg _))] at a
  exact ⟨f,le_sub_iff_add_le'.mpr a⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

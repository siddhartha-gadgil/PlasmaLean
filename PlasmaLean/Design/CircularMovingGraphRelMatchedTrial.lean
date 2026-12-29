/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSheetCurrent

/-! # The two trial pressure terms at the physical smoothing radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}
variable {M : ℝ} {V : Space → Space}
variable {I : Set Space} {f g : Space → ℝ} {a b : ℝ}

/-- A bounded continuous extension is sufficient for pressure size
and smoothness. The residual estimate uses additional regularity. -/
structure Extension (M : ℝ) (f : Space → ℝ) : Prop where
  continuous : Continuous f
  range : ∀ x, f x ∈ Icc (0:ℝ) M

def scalar (r : ℝ) (f : Space → ℝ) (x : Space) :=
  ∫ y, f y * density r (x-y)

theorem Extension.smooth (h : Extension M f) (p : 0 < r) :
    ContDiff ℝ ∞ (scalar r f) :=
  (compact p).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    h.continuous.locallyIntegrable (Mollifier.smooth r)

theorem Extension.integrable (h : Extension M f) (p : 0 < r) (x : Space) :
    Integrable (fun y => f y * density r (x-y)) := by
  apply (shift p x).bdd_mul (c:=M) h.continuous.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range y).1]
    exact (h.range y).2

theorem Extension.bounds (h : Extension M f) (p : 0 < r) (x : Space) :
    scalar r f x ∈ Icc (0:ℝ) M := by
  refine ⟨integral_nonneg (fun y => mul_nonneg (h.range y).1 (nonneg p _)),?_⟩
  have i := integral_mono (h.integrable p x) ((shift p x).const_mul M)
    (fun y => mul_le_mul_of_nonneg_right (h.range y).2 (nonneg p _))
  rwa [integral_const_mul,integral_sub_left_eq_self,probability p,mul_one] at i

def transition (r : ℝ) (O : Set Space) (f : Space → ℝ) (x : Space) :=
  (fraction r O x) * (1 - fraction r O x) * scalar r f x

def trial (r : ℝ) (I O : Set Space) (a b : ℝ) (f g : Space → ℝ) (x : Space) :=
  a * fraction r I x + b * (fraction r O x - fraction r I x) +
    (transition r I f x + transition r O g x) / 2

theorem smooth_fraction (h : Bornology.IsBounded O) (p : 0 < r) :
    ContDiff ℝ ∞ (fraction r O) := by
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  exact smooth_mass p

theorem smooth_transition (h : Extension M f) (m : Bornology.IsBounded O) (p : 0 < r) :
    ContDiff ℝ ∞ (transition r O f) :=
  ((smooth_fraction m p).mul (contDiff_const.sub (smooth_fraction m p))).mul (h.smooth p)

theorem smooth_trial (i : I ⊆ O) (b₀ : Bornology.IsBounded O)
    (u : Extension M f) (v : Extension M g) (p : 0 < r) :
    ContDiff ℝ ∞ (trial r I O a b f g) := by
  have c := smooth_fraction (b₀.subset i) p
  exact ((contDiff_const.mul c).add (contDiff_const.mul
    ((smooth_fraction b₀ p).sub c))).add (((smooth_transition u (b₀.subset i) p).add
      (smooth_transition v b₀ p)).div_const _)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

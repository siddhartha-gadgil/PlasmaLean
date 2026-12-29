/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPressure

/-! # From the geometric convolution data to the prepared layer -/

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
variable {r R L a b M : ℝ}

/-- In physical coordinates the kernel radius is `r=w`, the length is
`L`, and the rolling radius `R` is proportional to `L`. At reference
scale `y=x/L` the kernel radius is `w/L`, the length parameter is one,
and the rolling radius is fixed. The fields `inner` and `outer` below are
extensions of the squared magnetic jumps, not the smoothed extensions.
The measure is the sum of both surface measures. -/
structure Input where
  I : Set Space
  O : Set Space
  μ : Measure Space
  V : Space → Space
  inner : Space → ℝ
  outer : Space → ℝ
  S : Space → Space →ₗ[ℝ] Space

def Input.pressure (u : Input) (r a b : ℝ) := trial r u.I u.O a b u.inner u.outer

def Input.sources (u : Input) (r a b : ℝ) : Sources :=
  ⟨fraction r u.O,u.pressure r a b,sheetCurrent r u.μ u.V,u.S⟩

/-- `a,b` are the two constant scalar pressures (32 times the local
amounts for the calibrated packets). One common bound `M` controls
the sheet jumps, area, squared jump extensions and stress estimate. -/
structure Valid (r R L a b M : ℝ) (u : Input) : Prop where
  rolling : Rolling u.O R
  inside : u.I ⊆ u.O
  measurable : MeasurableSet u.I
  inner : Extension M u.inner
  outer : Extension M u.outer
  sheet : Sheet u.O r M u.μ u.V
  smooth : ∀ v, ContDiff ℝ ∞ (fun x => u.S x v)
  symmetric : ∀ x v w, ⟪u.S x v,w⟫ = ⟪v,u.S x w⟫
  stress : ∀ x v, |⟪u.S x v,v⟫| ≤ M * (r/L) * u.pressure r a b x * ‖v‖^2

def minimum (a b : ℝ) := min (min a b) lower
def maximum (a b M : ℝ) := max (max a b + M) (max M (currentMaximum M))

theorem minimum_pos (p : 0 < a) (q : 0 < b) : 0 < minimum a b :=
  lt_min (lt_min p q) lower_pos

theorem maximum_pos (a b M : ℝ) : 0 < maximum a b M :=
  lt_max_of_lt_right (lt_max_of_lt_right (currentMaximum_pos M))

variable {u : Input}

theorem Valid.layers (h : Valid r R L a b M u) (p : 0 < r) (q : r < R) (l : 0 < L)
    (i : 0 < a) (j : 0 < b) :
    LayerBounds (minimum a b) (maximum a b M) r L (thickening r u.O) (u.sources r a b) := by
  have m := h.rolling.bounded
  have b₀ (x : Space) := trial_bound (a:=a) (b:=b) h.inside h.inner h.outer p x
  have t := le_max_right (max a b + M) (max M (currentMaximum M))
  have g (x : Space) : 0 ≤ u.pressure r a b x :=
    (mul_nonneg (lt_min i j).le (range p u.O x).1).trans (b₀ x).1
  refine ⟨region h.rolling p q,m.thickening.isCompact_closure,smooth_fraction m p,range p u.O,
    fun _ => support h.rolling p q.le,⟨_,regular h.rolling p q.le⟩,
    smooth_trial h.inside m h.inner h.outer p,h.sheet.smooth p,h.smooth,?_,?_,?_,h.symmetric⟩
  · intro x
    have k := (range p u.O x).1
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) k).trans (b₀ x).1,
      (b₀ x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) k)⟩
  · exact h.sheet.bound h.rolling p q.le (min_le_right _ _) ((le_max_right _ _).trans t)
  intro x v
  exact (h.stress x v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans t) (div_pos p l).le) (g x)) (sq_nonneg _))

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

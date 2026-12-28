/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialData

/-! # Derivative of a minimum from a quadratic comparison -/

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

namespace Gap

open Material WallVacuum

/-- A minimizing comparison with a fixed trial field. A quadratic
bound on the improvement suffices for differentiating the value. -/
theorem envelope {t : ℝ} {I : Set ℝ} {f m : ℝ → ℝ} {d L : ℝ}
    (eq : m t = f t) (hf : HasDerivAt f d t)
    (h : ∀ᶠ s in 𝓝[I] t, m s ≤ f s ∧ f s ≤ m s + L*(s-t)^2) :
    HasDerivWithinAt m d I t := by
  have g : HasDerivWithinAt (f-m) 0 I t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have lim : Tendsto (fun s => L*|s-t|) (𝓝[I \ {t}] t) (𝓝 0) := by
      have c : Continuous (fun s => L*|s-t|) := by fun_prop
      simpa using (c.continuousWithinAt (s:=I \ {t}) (x:=t)).tendsto
    apply squeeze_zero_norm' _ lim
    filter_upwards [h.filter_mono (nhdsWithin_mono _ sdiff_subset),
      self_mem_nhdsWithin] with s a b
    have ne : s - t ≠ 0 := sub_ne_zero.mpr b.2
    rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,eq,sub_self,sub_zero,Real.norm_eq_abs,
      abs_div,abs_of_nonneg (sub_nonneg.mpr a.1),div_le_iff₀ (abs_pos.mpr ne),mul_assoc,
      ← sq, sq_abs]
    linarith only [a.2]
  simpa using hf.hasDerivWithinAt.sub g

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

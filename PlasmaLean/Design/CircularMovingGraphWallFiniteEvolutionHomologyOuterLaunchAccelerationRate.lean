/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationCells

/-! # One-sided second derivative tests at moving contacts -/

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

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


theorem sign_right {f : ℝ → ℝ} (d : HasDerivAt f r 0)
    (w : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) : r ≤ 0 := by
  have i := (hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsGT_le_nhdsNE _)
  apply le_of_tendsto i
  filter_upwards [w,self_mem_nhdsWithin] with t ht h
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr (le_of_lt h))

/-- The reciprocal contact fixes the sign of the initial slope even
if only the forward pulse is considered. -/
theorem sign_second {f g h : ℝ → ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (e : HasDerivAt g r 0)
    (i : HasDerivAt h (-g 0) 0)
    (w : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0)
    (v : ∀ᶠ t in 𝓝[>] (0:ℝ), h t ≤ h 0) : g 0 = 0 ∧ r ≤ 0 := by
  have z := le_antisymm (sign_right (d 0) w) (neg_nonpos.mp (sign_right i v))
  refine ⟨z,?_⟩
  by_contra! a
  have y := ((hasDerivAt_iff_tendsto_slope.mp e).mono_left
    (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds a)
  obtain ⟨b,p,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (w.and y)
  obtain ⟨t,ht,lt⟩ := exists_between (show 0 < b from p)
  obtain ⟨q,hq,k⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  have u : 0 < _root_.slope g 0 q := (s ⟨hq.1,hq.2.trans lt⟩).2
  rw [slope_def_field,z,sub_zero,sub_zero,k] at u
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (s ⟨ht,lt⟩).1)
      (sub_nonneg.mpr ht.le)) hq.1.le)) u

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

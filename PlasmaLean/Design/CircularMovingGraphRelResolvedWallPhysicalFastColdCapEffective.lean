/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapInward

/-! # Finite-radius gradient estimate for every part of the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem Secants.full (s : Secants O f K) (l : Level b f)
    (d : 0 < r) (k : K*r ≤ 0.001) (h : p ∈ frontier O) (i : p ∈ ball z₀ r)
    (e : z₀ ∈ O) : 0.48 ≤ fraction r O z₀ := by
  let z := z₀ + (0.01*r) • gradient f p
  have q : 1 ≤ 2 * fraction r O z := by
    apply reflect_half d b.regular.op.measurableSet
    intro v hv
    rcases le_total ⟪v,gradient f p⟫ 0 with a|a
    · exact Or.inl (s.inward_half l d k h i e v hv a)
    exact Or.inr (s.inward_half l d k h i e (-v) (by rwa [norm_neg])
      (by rw [inner_neg_left]; exact neg_nonpos.mpr a))
  have j := (le_abs_self _).trans (nearby d b.regular.bd b.regular.op.measurableSet z z₀)
  have w : ‖z-z₀‖ = 0.01*r := by
    rw [show z-z₀ = (0.01*r) • gradient f p from add_sub_cancel_left _ _,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 0.01*r),sheet_unit l h,mul_one]
  rw [w,show 1.289/r*(0.01*r) = 0.01289 from by field_simp; norm_num] at j
  linarith only [q,j]

theorem Secants.effective (s : Secants O f K) (l : Level b f)
    (a : VectorGauss b f) (d : 0 < r) (k : K*r ≤ 0.001)
    (h : p ∈ frontier O) (i : p ∈ ball z₀ r) :
    cold (fraction r O z₀) * (r * ‖gradient (fraction r O) z₀‖) ≤
      17.53 * fraction r O z₀ := by
  have v := Mollifier.range d O z₀
  have w := cold_range v
  rcases le_or_gt (1/4) (fraction r O z₀) with j|j
  · refine (mul_le_of_le_one_left (mul_nonneg d.le (norm_nonneg _)) w.2).trans
      ((warm d b.regular.bd b.regular.op.measurableSet z₀).trans ?_)
    linarith only [j]
  have u : z₀ ∉ O := fun e => by linarith only [s.full l d k h i e,j]
  obtain ⟨y,n,t,g⟩ := s.exterior l u d k h i
  rcases v.1.eq_or_lt with m|m
  · have y := g.gradient_cost l a
    rw [← m,mul_zero] at y
    rw [← m,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (cold_range (s:=0) ⟨le_rfl,zero_le_one⟩).1.le y
  refine g.cooled_cost l a ⟨m,v.2⟩ (Ioc_subset_Icc_self w) ?_
  rw [cold_low j.le,one_div,inv_mul_eq_div]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

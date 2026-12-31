/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeAverage

/-! # Uniform cap control with the shifted envelope -/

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

namespace EdgePrice

theorem cooled_cost (g : Geometry O f z₀ p n r t L) (l : Level b f)
    (j : VectorGauss b f) (p₀ : fraction r O z₀ ∈ Ioc (0:ℝ) 1)
    (a : ξ ∈ Icc (0:ℝ) 1)
    (c : ξ ≤ ((1-Real.log (fraction r O z₀)/30)⁻¹)^6) :
    ξ * (r * ‖gradient (fraction r O) z₀‖) ≤ 15.61 * fraction r O z₀ := by
  have e := gradient_cost g l j
  refine (mul_le_mul_of_nonneg_left e a.1).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p₀.1.le
  have d := depth_pos g.depth
  rcases le_total (Cap.depth t) 1.6 with m|m
  · have u := (envelope_pos d).le
    unfold envelope at u ⊢
    refine (mul_le_of_le_one_left u a.2).trans ?_
    nlinarith only [d,m]
  have h := log_floor g b.regular.op.measurableSet p₀.1 m
  have w := Real.log_nonpos p₀.1.le p₀.2
  refine le_trans (mul_le_mul_of_nonneg_right c (envelope_pos d).le) ?_
  rw [show 1-Real.log (fraction r O z₀)/30 =
    (30-Real.log (fraction r O z₀))/30 from by ring]
  exact cooled (by linarith only [w]) m h

theorem effective (s : Secants O f K) (l : Level b f)
    (a : VectorGauss b f) (d : 0 < r) (k : K*r ≤ 0.001)
    (h : p ∈ frontier O) (i : p ∈ ball z₀ r) :
    cold (fraction r O z₀) * (r * ‖gradient (fraction r O) z₀‖) ≤
      15.61 * fraction r O z₀ := by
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
  refine EdgePrice.cooled_cost g l a ⟨m,v.2⟩ (Ioc_subset_Icc_self w) ?_
  rw [cold_low j.le,one_div,inv_mul_eq_div]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

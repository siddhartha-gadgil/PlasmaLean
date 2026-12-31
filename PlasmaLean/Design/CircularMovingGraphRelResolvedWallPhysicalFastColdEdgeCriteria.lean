/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgePressure

/-! # A pressure sensitive test at any specified device scale -/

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

variable {G : ℝ}

/-- The last condition is required only in the dilute rim. Any lower
estimate for the local squared-jump average may be substituted. -/
structure Criteria (J : Gaps u) (r G : ℝ) : Prop where
  radius : 0 < r
  price : 0 ≤ G
  sep : Separate v r
  inner : ∃ t : ℝ, 0 < t ∧ Coherent (inside v) u.f r t ∧
    ∀ y ∈ frontier (inside v), 1.289 * ‖u.weight y‖ ≤ t * G * 28.8
  outer : ∃ K, Secants (outsideRegion v) u.g K ∧ K*r ≤ 0.001
  middle : ∀ y ∈ frontier (outsideRegion v), 15 * ‖u.weight y‖ ≤ 0.999998 * G * 28.8
  rim : ∀ z, fraction r (outsideRegion v) z ≤ 0.01 →
    ∀ y ∈ frontier (outsideRegion v), y ∈ ball z r →
      (354/360 * 15.61) * ‖u.weight y‖ ≤ 0.999998 * G * (28.8 + 0.495*scalar r J.G z)

theorem Criteria.current (a : Criteria J r G) :
    CurrentPrice J tariff r G := by
  refine JumpCost.current ?_ rate_scale a.radius a.price
  intro z y h i
  have b := pressure_min J a.radius z
  have j := Mollifier.range a.radius (outsideRegion v) z
  have w := rate_scale.bounds j
  rcases h with k|k
  · have v₀ := fraction_inside a.radius (a.sep.inner z y i k)
    rw [v₀] at b w ⊢
    obtain ⟨t,p,n,c⟩ := a.inner
    refine estimate p a.price zero_le_one ?_ (norm_nonneg _) (c y k) b
    rw [mul_left_comm t,mul_left_comm t,a.sep.only_inner u a.radius i k,mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (n.bound u.first a.radius k i) a.radius.le) w.1.le).trans ?_
    exact (mul_le_of_le_one_left (mul_nonneg a.radius.le (norm_nonneg _)) w.2).trans
      (warm a.radius (innerFace v).regular.bd v.v.dom.oi.measurableSet z)
  obtain ⟨K,g,m⟩ := a.outer
  have n := g.coherent u.last (show 0.999998 ≤ 1 - 2*(K*r)^2 from by
    nlinarith only [mul_pos g.pos a.radius,m])
  have s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (n.bound u.last a.radius k i) a.radius.le) w.1.le
  rw [a.sep.only_outer u a.radius i k]
  rcases le_or_gt (fraction r (outsideRegion v) z) 0.01 with e|e
  · have t : 0 ≤ scalar r J.G z :=
      integral_nonneg (fun y => mul_nonneg (J.last.nonnegative _) (Mollifier.nonneg a.radius _))
    refine lowered (by norm_num) a.price j.1 ?_ (norm_nonneg _)
      (a.rim z e y k i) (extra J a.radius z e t le_rfl)
    rw [mul_left_comm (0.999998:ℝ),mul_left_comm (0.999998:ℝ)]
    refine s.trans ?_
    rw [tariff,ite_eq_left e,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (effective g u.last (outer_gauss u.last) a.radius m k i) (by norm_num)
  refine estimate (by norm_num) a.price j.1 ?_ (norm_nonneg _) (a.middle y k) b
  rw [mul_left_comm (0.999998:ℝ),mul_left_comm (0.999998:ℝ)]
  refine s.trans ?_
  rw [tariff,ite_eq_right e.not_ge,one_mul]
  exact EdgePrice.middle g u.last (outer_gauss u.last) a.radius m k i e.le

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapEffective

/-! # From interface curvature and current jumps to a launch price -/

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

variable {G : ℝ}

/-- A finite-radius sufficient test, using only chords, normal directions,
surface jumps and the placement of the two sheets. -/
structure Conditions (u : Traces v) (r G : ℝ) : Prop where
  radius : 0 < r
  price : 0 ≤ G
  sep : Separate v r
  inner : ∃ t : ℝ, 0 < t ∧ Coherent (inside v) u.f r t ∧
    ∀ y ∈ frontier (inside v), 1.289 * ‖u.weight y‖ ≤ t * G * 28.8
  outer : ∃ K, Secants (outsideRegion v) u.g K ∧ K*r ≤ 0.001
  jump : ∀ y ∈ frontier (outsideRegion v), 17.53 * ‖u.weight y‖ ≤ 0.999998 * G * 28.8

theorem estimate {X B θ : ℝ} (p : 0 < t) (q : 0 ≤ G) (d : 0 ≤ θ)
    (m : t * X ≤ K * θ) (s : 0 ≤ B) (h : K * B ≤ t * G * 28.8)
    (u : 28.8 * θ ≤ P) : X * B ≤ G * P := by
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [mul_le_mul_of_nonneg_right m s,mul_le_mul_of_nonneg_right h d,
    mul_le_mul_of_nonneg_left u (mul_nonneg p.le q)]

theorem Conditions.current (a : Conditions u r G) (J : Gaps u) :
    CurrentPrice J cold r G := by
  refine JumpCost.current ?_ scale_cold a.radius a.price
  intro z y h i
  have b := pressure_min J a.radius z
  have j := Mollifier.range a.radius (outsideRegion v) z
  have w := cold_range j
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
  refine estimate (by norm_num) a.price j.1 ?_ (norm_nonneg _) (a.jump y k) b
  rw [mul_left_comm (0.999998:ℝ),mul_left_comm (0.999998:ℝ),a.sep.only_outer u a.radius i k]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (n.bound u.last a.radius k i) a.radius.le) w.1.le).trans
      (g.effective u.last (outer_gauss u.last) a.radius m k i)

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

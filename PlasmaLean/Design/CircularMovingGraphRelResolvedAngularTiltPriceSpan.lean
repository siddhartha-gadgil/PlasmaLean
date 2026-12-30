/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTrace
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceClock

/-! # A sharp-sheet criterion for growth in all polarizations -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
variable {R : ℝ}

def exterior (v : Device τ β) := v.H + v.v.correction.Y

def discontinuity (v : Device τ β) := exterior v - v.v.G

/-- The sign convention is the outward normal crossed with the
exterior trace minus the shell trace. -/
def sheet (v : Device τ β) (q : ℝ × ℝ) :=
  Fields.cross (-(outerFace v).n q) (discontinuity v ((outerFace v).F q))

def SharpSpan (v : Device τ β) :=
  ∀ e : Space, ‖e‖ = 1 → ∃ q, ⟪e,sheet v q⟫ ≠ 0

theorem outer_point (u : Traces v) (q : ℝ × ℝ) :
    (outerFace v).F q ∈ frontier (outsideRegion v) := by
  rw [u.last.front]
  exact mem_range_self q

theorem sheet_value (u : Traces v) (q : ℝ × ℝ) :
    u.weight ((outerFace v).F q) = sheet v q := by
  let p := (outerFace v).F q
  have i := outer_point u q
  have l : p ∉ closure (Mollifier.inside v) := by
    rw [v.v.dom.oo.frontier_eq] at i
    exact fun h => i.2 (v.v.nested h)
  have n : p ∉ frontier (Mollifier.inside v) :=
    fun h => l (frontier_subset_closure h)
  have b := u.extension.shell (show p ∈ closure (outsideRegion v) \ Mollifier.inside v from
    ⟨frontier_subset_closure i,fun h => l (subset_closure h)⟩)
  rw [Traces.weight,twoJumps,piecewise_eq_of_notMem _ _ _ n,Mollifier.jump,u.last.normal,
    b,sheet,discontinuity,exterior,Pi.sub_apply,Pi.sub_apply,Pi.add_apply]
  rw [← crossBilinear_apply,← crossBilinear_apply,map_neg]
  change _ = - (crossBilinear _ _)
  rw [← map_neg]
  congr 1
  abel

theorem SharpSpan.active (s : SharpSpan v) (o : Rolling (outsideRegion v) R) (m : w/Λ < R)
    (a : 0 < δ) {e : Space} (h : ‖e‖ = 1) : ¬ Perpendicular d (rim v w Λ δ) e := by
  intro i
  obtain ⟨q,k⟩ := s e h
  exact k (by rw [← sheet_value u]; exact sharp_projection o m a i (outer_point u q))

theorem SharpSpan.margin (s : SharpSpan v)
    (o : Rolling (outsideRegion v) R) (m : w/Λ < R)
    (d : BalancedPulse b W S w Λ L F hi rate)
    (a : 0 < δ) : ∃ c > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
      c ≤ ‖pair d (rim v w Λ δ) e‖ := by
  have j : (sphere (0:Space) 1).Nonempty := by
    exact ⟨_,mem_sphere_zero_iff_norm.mpr ((outerFace v).unit 0)⟩
  obtain ⟨e,n,k⟩ := (isCompact_sphere (0:Space) 1).exists_isMinOn j
    (pair d (rim v w Λ δ)).continuous.norm.continuousOn
  have l : pair d (rim v w Λ δ) e ≠ 0 := fun z =>
    s.active o m a (mem_sphere_zero_iff_norm.mp n) (pair_zero_perpendicular z)
  exact ⟨_,norm_pos_iff.mpr l,fun _ h => k (mem_sphere_zero_iff_norm.mpr h)⟩

theorem SharpSpan.floor (s : SharpSpan v) (o : Rolling (outsideRegion v) R)
    (m : w/Λ < R) (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) :
    let D := rim v w Λ δ
    ∃ c > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      c*(1+s+t)^2 ≤ price D e (affine dc s t) := by
  intro D
  obtain ⟨μ,q,k⟩ := s.margin o m dc a
  obtain ⟨c,u,b⟩ := weighted_floor r p a
  let η := min 1 μ
  have j : 0 < η := lt_min zero_lt_one q
  refine ⟨c*η^2,by positivity,?_⟩
  intro e n x hx y hy
  have c : η*(1+x+y) ≤ 1+(x+y)*‖pair dc D e‖ := by
    rw [show η*(1+x+y) = η+(x+y)*η by ring]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (k e n)) (add_nonneg hx hy))
  rw [mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 2) u.le).trans
    (b e n x hx y hy)

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

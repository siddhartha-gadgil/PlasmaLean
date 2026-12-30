/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDepartureDensity

/-! # An obstruction to retaining fast thermal launch cohorts on small spheres -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Departure
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree
variable {r v T : ℝ} {x : Space}

/-- A strict exterior reading during the lifetime before time T, within the pulse.
Rational witnesses give a Borel event even before completion. -/
def prompt (x : Space) (r T : ℝ) : Set Book :=
  ⋃ (q : ℚ) (_ : (q:ℝ) ∈ Ioo (0:ℝ) T ∩ I),
    active q ∩ {z | r < dist (particlePosition z q) x}

def retained (x : Space) (r T : ℝ) (i : Fin 4) (v : ℝ) : Set Book :=
  (fast i v ∩ {z | particlePosition z 0 ∈ ball x r}) \ prompt x r T

theorem prompt_meas : MeasurableSet (prompt x r T) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    active_meas.inter (measurableSet_lt measurable_const
      ((position_meas _).dist measurable_const))

theorem retained_meas : MeasurableSet (retained x r T i v) :=
  (fast_meas.inter (measurableSet_ball.preimage (position_meas _))).diff prompt_meas

theorem delayed_of_retained (pv : 0 < v) (pr : 0 < r) (b : 2*r < v*T)
    (n : ℕ) (s : 2*r < v*min 10 (scale n)) (m : z ∈ retained x r T i v) :
    z ∈ delayed i v n := by
  obtain ⟨⟨a,l⟩,k⟩ := m
  have h : 0 < 2*r/v := by positivity
  have c : 2*r/v < min T (min 10 (scale n)) :=
    lt_min ((div_lt_iff₀ pv).mpr (b.trans_eq (mul_comm _ _)))
      ((div_lt_iff₀ pv).mpr (s.trans_eq (mul_comm _ _)))
  obtain ⟨q,g,w⟩ := exists_rat_btwn c
  obtain ⟨u,t⟩ := lt_min_iff.mp w
  obtain ⟨j,e⟩ := lt_min_iff.mp t
  have p := h.trans g
  refine ⟨a,mem_iUnion₂.mpr ⟨q,⟨p,e.le⟩,?_⟩⟩
  by_cases d : (z last).1 < q
  · exact Or.inl d
  right
  by_contra! y
  apply k
  refine mem_iUnion₂.mpr ⟨q,⟨⟨p,u⟩,p.le,j.le⟩,⟨a.1.1.trans p.le,le_of_not_gt d⟩,?_⟩
  have f := dist_triangle_right (particlePosition z q) (particlePosition z 0) x
  change r < dist (particlePosition z q) x
  linarith only [f,mem_ball.mp l,y,(div_lt_iff₀ pv).mp g]

/-- For every fixed speed threshold v > 0 and almost every centre, the
launch cohort faster than v but still retained at time T has size
o(volume of the ball) as r tends to zero, uniformly over T > 2r/v.
This uses only the initial derivative and positive particle lifetime. -/
theorem microscopic (p : Gross.Tree.Kinetic.Dynamics D y i P) (pv : 0 < v) :
    ∀ᵐ x ∂volume, ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ T : ℝ, 2*r < v*T →
      P (retained x r T i v) < η * volume (ball x r) := by
  filter_upwards [small p v] with x h η k
  obtain ⟨n,a⟩ := h η k
  have u := mul_pos pv (lt_min (by norm_num : (0:ℝ) < 10) (scale_pos n))
  filter_upwards [a,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos u))]
    with r g (b : 0 < r) (e : r < _) T m
  rw [source,Measure.map_apply (position_meas 0) measurableSet_closedBall,
    Measure.restrict_apply (measurableSet_closedBall.preimage (position_meas 0))] at g
  apply lt_of_le_of_lt _ g
  apply measure_mono
  intro z j
  exact ⟨ball_subset_closedBall j.1.2,delayed_of_retained pv b m n (by linarith only [e]) j⟩

end Departure

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

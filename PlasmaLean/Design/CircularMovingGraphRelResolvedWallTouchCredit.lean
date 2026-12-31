/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchIndicators

/-! # Cost of the two endpoint observations and occupation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

variable {H : Set Book} {a b c : ℝ} {g : Kinetic.State → ℝ}
    {Z : Book}

def passage (V : Set Space) (z : Book) :=
  flag (atStamp V first) z + flag (atStamp V last) z + span (flag (site V)) z

def coverage (D : Set Space) (y : SI.System W) (i : Fin 4) (Q : Measure Book) (V : Set Space) :=
  Q.real (atStamp V first) + Q.real (atStamp V last) +
    (occupied D y i 0 10).real (site V)

theorem span_mark (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) :
    Integrable (span (flag T)) Q ∧
      (∫ z, span (flag T) z ∂Q) = (occupied D y i 0 10).real T := by
  have := occupied_finite o y i 0 10
  exact ⟨span_int q (flag_meas t) (flag_int t),
    (q.mean o (flag_meas t) (flag_int t)).trans (flag_mean t)⟩

theorem cost_mean (o : Cuts.Regular D) (q : Process D y i Q)
    (m : MeasurableSet V) :
    Integrable (passage V) Q ∧ (∫ z, passage V z ∂Q) = coverage D y i Q V := by
  have := q.finite
  have x := flag_int (m := Q) (stamp_meas m first)
  have z := flag_int (m := Q) (stamp_meas m last)
  obtain ⟨g,h⟩ := span_mark o q (site_meas m)
  refine ⟨(x.add z).add g,?_⟩
  unfold passage coverage
  rw [integral_add (show Integrable (fun t => flag (atStamp V first) t +
    flag (atStamp V last) t) Q from x.add z) g,integral_add x z,flag_mean (stamp_meas m first),
    flag_mean (stamp_meas m last),h]

def debt (T : Set Kinetic.State) (V : Set Space) (H : Set Book)
    (a b c : ℝ) (z : Book) :=
  a * span (flag T) z - b * passage V z - 12 * c * flag H z

theorem debt_mean (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) (m : MeasurableSet V) (s : MeasurableSet H)
    (a b c : ℝ) :
    Integrable (debt T V H a b c) Q ∧
      (∫ z, debt T V H a b c z ∂Q) =
        a * (occupied D y i 0 10).real T - b * coverage D y i Q V - 12 * c * Q.real H := by
  have := q.finite
  obtain ⟨x,X⟩ := span_mark o q t
  obtain ⟨y,Y⟩ := cost_mean o q m
  have z := flag_int (m := Q) s
  refine ⟨((x.const_mul a).sub (y.const_mul b)).sub (z.const_mul _),?_⟩
  unfold debt
  have w : Integrable (fun t => a * span (flag T) t - b * passage V t) Q :=
    (x.const_mul a).sub (y.const_mul b)
  rw [integral_sub w (z.const_mul (12*c)),
    integral_sub (x.const_mul a) (y.const_mul b),integral_const_mul,integral_const_mul,
    integral_const_mul,X,Y,flag_mean s]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

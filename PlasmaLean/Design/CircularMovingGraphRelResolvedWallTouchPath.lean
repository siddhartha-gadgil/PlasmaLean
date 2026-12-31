/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchLived

/-! # Integrate the detector income from entry to termination -/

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

theorem span_mono (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) (m : MeasurableSet V) (l : MeasurableSet U)
    (h : u ∈ tests y i)
    (j : ∀ᵐ z ∂occupied D y i 0 10,
      a * flag T z ≤ u.2.1 z + (b * flag V z.2.1 + c * flag U z.2.1)) :
    ∀ᵐ z ∂Q, a * span (flag T) z ≤ span u.2.1 z +
      (b * span (flag (site V)) z + c * span (flag (site U)) z) := by
  have := occupied_finite o y i 0 10
  obtain ⟨_,v,w⟩ := Process.regularity o h
  have s {G : Set Kinetic.State} (g : MeasurableSet G) :=
    (q.integrable _ (flag_meas g) (flag_int g)).1
  filter_upwards [(q.integrable _ v w).1,s t,s (site_meas m),s (site_meas l),
    occupied_history o q j] with z f g x y e
  have u₀ : IntegrableOn (fun t => b * flag (site V) (travel z t) +
      c * flag (site U) (travel z t)) (lived z) :=
    (x.const_mul b).add (y.const_mul c)
  unfold span
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (x.const_mul b) (y.const_mul c), ← integral_add f u₀]
  refine integral_mono_ae (g.const_mul a) (f.add u₀) ?_
  filter_upwards [e] with t r
  simpa only [Pi.add_apply,site_flag] using r

theorem Account.path (j : Account D y i u T V U a b c)
    (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) (m : MeasurableSet V) (l : MeasurableSet U)
    (p : 0 ≤ c) (H : Set Book) :
    ∀ᵐ z ∂Q, (seen U z → z ∈ H) → debt T V H a b c z ≤ -jump u z := by
  filter_upwards [span_mono o q t m l j.mem j.earn, jump_value q j.mem,
    passage_le q U H] with z e g r
  intro w
  have h := mul_le_mul_of_nonneg_left (r w) p
  have f := (abs_le.mp (j.cost (z first))).1
  have d := (abs_le.mp (j.cost (z last))).2
  change jump u z = _ - span u.2.1 z at g
  rw [passage,stamp_flag,stamp_flag] at h
  rw [debt,passage,stamp_flag,stamp_flag]
  linarith only [h,f,d,e,g]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroNoise
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalSupport

/-! # Lifting a bounded correction to the whole lifetime, including endpoints -/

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
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

theorem active_bound (o : Cuts.Regular D) (q : Process D y i Q)
    {f : Kinetic.State → ℝ} (c : Continuous f)
    (h : ∀ᵐ z ∂occupied D y i 0 10, f z ≤ C) :
    ∀ᵐ z ∂Q, (z first).1 ≠ (z last).1 → ∀ a ∈ I, f (travel z a) ≤ C := by
  have k := (q.occupation o).quasiMeasurePreserving.ae h
  rw [Process.exposure, ae_restrict_iff' Process.spanTime_meas] at k
  filter_upwards [Measure.ae_ae_of_ae_prod k, q.support, q.histories, WallTail.ends q]
    with z e hz j l m
  have w : ∀ᵐ t ∂volume.restrict (Icc (z first).1 (z last).1), f (travel z t) ≤ C := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hz e,
      ae_restrict_mem (measurableSet_Ioc (a:=(z first).1) (b:=(z last).1))] with t a b
    exact a (Ioc_subset_Icc_self b)
  have r := (c.comp_continuousOn j.1).mono l.1
  have i : (fun t => min (f (travel z t)) C) =ᵐ[
      volume.restrict (Icc (z first).1 (z last).1)] (f ∘ travel z) :=
    w.mono fun _ h => min_eq_left h
  have u (a) (g : a ∈ Icc (z first).1 (z last).1) : f (travel z a) ≤ C :=
    (Measure.eqOn_of_ae_eq i (r.inf continuousOn_const) r
      (by rw [closure_interior_Icc m]) g).ge.trans (min_le_right _ _)
  intro a g
  obtain ⟨_, _, b, s, t, _⟩ := j
  rcases lt_or_ge a (z first).1 with p|p
  · have d := u _ (left_mem_Icc.mpr b)
    rw [s _ ⟨g.1, p.le⟩]
    rwa [s _ ⟨(l.1 (left_mem_Icc.mpr b)).1, le_rfl⟩] at d
  rcases le_or_gt a (z last).1 with v|v
  · exact u _ ⟨p, v⟩
  have d := u _ (right_mem_Icc.mpr b)
  rw [t _ ⟨v.le, g.2⟩]
  rwa [t _ ⟨le_rfl, (l.1 (right_mem_Icc.mpr b)).2⟩] at d

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailMeasured

/-! # Lift the occupied momentum bound to every instant of each record -/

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
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

open WallDiffusion

theorem time_support (q : Process D y i Q) (b : Cuts.Regular D)
    (u : Support D y i P) :
    ∀ᵐ z ∂Q, ∀ᵐ t ∂volume.restrict (Icc (z first).1 (z last).1),
      ‖particleMomentum z t‖ ≤ P := by
  have k := (q.occupation b).quasiMeasurePreserving.ae u
  rw [Process.exposure, ae_restrict_iff' Process.spanTime_meas] at k
  filter_upwards [Measure.ae_ae_of_ae_prod k, q.support] with z h hz
  rw [← restrict_Ioc_eq_restrict_Icc]
  have j := ae_restrict_of_ae_restrict_of_subset hz h
  filter_upwards [j, ae_restrict_mem (measurableSet_Ioc (a := (z first).1)
    (b := (z last).1))] with t m ht
  exact m (Ioc_subset_Icc_self ht)

/-- The entry bound handles singleton lifetimes. For positive lifetime
continuity upgrades occupation support to both endpoints. -/
theorem path_support (q : Process D y i Q) (b : Cuts.Regular D)
    (u : Support D y i P) (p : ∀ᵐ z ∂incoming D y i 0 10, ‖z.2.2‖ ≤ P) :
    ∀ᵐ z ∂Q, ∀ t ∈ Icc (z first).1 (z last).1, ‖particleMomentum z t‖ ≤ P := by
  rw [← q.entry_map] at p
  have e := ae_of_ae_map (measurable_pi_apply first).aemeasurable p
  filter_upwards [time_support q b u, e, q.histories, WallTail.ends q] with z l m h k
  intro t ht
  rcases eq_or_ne (z first).1 (z last).1 with j | j
  · rw [particleMomentum, h.2.2.2.1 t ⟨(k.1 ht).1, ht.2.trans j.ge⟩]
    exact m
  have c : ContinuousOn (fun t => ‖particleMomentum z t‖) (Icc (z first).1 (z last).1) :=
    (h.1.snd.snd.norm).mono k.1
  have d : (fun t => min ‖particleMomentum z t‖ P) =ᵐ[
      volume.restrict (Icc (z first).1 (z last).1)] (fun t => ‖particleMomentum z t‖) :=
    l.mono fun _ r => min_eq_left r
  have g := Measure.eqOn_of_ae_eq d (c.inf continuousOn_const) c
    (by rw [closure_interior_Icc j])
  exact (g ht).ge.trans (min_le_right _ _)

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

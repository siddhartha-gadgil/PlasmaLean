/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineSplice

/-! # Continuity and the physical velocity bound on every joined path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


theorem active_velocity (z : Outcome) (r : ℝ) :
    velocity z r = SI.speed 3 (activeOn particleMomentum z r) := by
  cases z with
  | inl z => rfl
  | inr z =>
    by_cases a : z.2.1.2.2.2 < r <;>
      simp [velocity,activeOn,splitAt,a,particleVelocity]

theorem active_kinetic (z : Outcome) (r : ℝ) :
    kinetic z r = SI.kinetic 3 (activeOn particleMomentum z r) := by
  cases z with
  | inl z => rfl
  | inr z =>
    by_cases a : z.2.1.2.2.2 < r <;>
      simp [kinetic,activeOn,splitAt,a,particleEnergy]

theorem active_power (y : SI.System W) (z : Outcome) (r : ℝ) :
    power y z r = SI.charge 3 * ⟪y.E r (position z r),velocity z r⟫ := by
  cases z with
  | inl z => rfl
  | inr z =>
    by_cases a : z.2.1.2.2.2 < r <;>
      simp [power,position,velocity,activeOn,splitAt,a,electricPower]

theorem active_momentum (q : Helium s) (d : Regular D) :
    ∀ᵐ z ∂law q, ∀ t : I, activeOn particleMomentum z t.val = momentum t z := by
  rw [law,ae_add_measure_iff]
  refine ⟨left_embed.ae_map_iff.mpr ?_,right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards [q.persists d] with z h t
    simp [activeOn,momentum,onFast,h.2.2,min_eq_left t.property.2]
  filter_upwards with z t
  by_cases a : z.2.1.2.2.2 < t.val
  · simp [activeOn,momentum,splitAt,a]
  simp [activeOn,momentum,splitAt,a,onFast,min_eq_left (not_lt.mp a)]

theorem spatial (q : Helium s) (d : Regular D) :
    ∀ᵐ z ∂law q, LipschitzOnWith ⟨SI.light,Spatial.light_pos.le⟩
      (position z) (Icc (birth z) 10) := by
  filter_upwards [balances q d] with z h
  have k (r : ℝ) (i : r ∈ Icc (birth z) 10)
      (l : ℝ) (j : l ∈ Icc (birth z) 10) (e : r ≤ l) :
      dist (position z l) (position z r) ≤ SI.light * dist l r := by
    rw [dist_eq_norm_sub,h.1.increment r l i.1 e j.2,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr e)]
    have b (t : ℝ) (_ : t ∈ Ioc r l) : ‖velocity z t‖ ≤ SI.light := by
      rw [active_velocity]; exact SI.speed_le _ _
    have m : volume (Ioc r l) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    simpa only [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr e)]
      using norm_setIntegral_le_of_norm_le_const m b
  apply LipschitzOnWith.of_dist_le_mul
  intro r i l j
  rcases le_total l r with e|e
  · exact k l j r i e
  rw [dist_comm,dist_comm r]
  exact k r i l j e

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

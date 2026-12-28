/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneLaw

/-! # From almost-everywhere source bounds to every profile value -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

variable {P : Parameters} {s : Transfer.Sensors}

open Rel.Transfer (Sensors)
variable {A N₀ R : ℝ} {pa : 0 ≤ A}

theorem slope_bound {U : Set Space} (h : IsOpen U) {i : Fin 6} {m : ℝ}
    (u : ∀ᵐ x, x ∈ U → dt p.profile t (i,x) ≤ m)
    {x : Space} (hx : x ∈ U) : dt p.profile t (i,x) ≤ m := by
  have c : Continuous (fun x => dt p.profile t (i,x)) := by
    simp_rw [p.dt_eq]
    exact continuous_const.mul ((p i).slope_cont _)
  have a : (fun x => max (dt p.profile t (i,x)) m) =ᵐ[volume.restrict U] (fun _ => m) := by
    filter_upwards [ae_restrict_of_ae u,ae_restrict_mem h.measurableSet] with x d g
    exact max_eq_right (d g)
  exact (le_max_left ..).trans_eq (Measure.eqOn_open_of_ae_eq a h
    (c.max continuous_const).continuousOn continuousOn_const hx)

theorem upper_by_slope {y : Species.Momentum} {d : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (u : ∀ s ∈ Ioo (0:ℝ) 10, dt p.profile s y ≤ d) :
    value p.profile t y ≤ value p.profile 0 y + d * t := by
  let g := fun s => value p.profile s y
  have q (s : ℝ) : HasDerivAt g (dt p.profile s y) s := by
    rw [show dt p.profile s y = N * (p y.1).partialTime s y.2 from p.dt_eq _ _ _]
    exact ((p y.1).partialTime_spec y.2 s).const_mul N
  have k (s : ℝ) : HasDerivAt (fun r => g r - d * r) (dt p.profile s y - d) s := by
    have h := (q s).sub (((hasDerivAt_id' s).const_mul d))
    rw [mul_one] at h
    exact h
  have b : AntitoneOn (fun r => g r - d * r) (Icc (0:ℝ) 10) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (continuous_iff_continuousAt.mpr (fun r => (k r).continuousAt)).continuousOn
      (fun x _ => (k x).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact fun s hs => sub_nonpos.mpr (u s hs)
  have l := b (show (0:ℝ) ∈ Icc (0:ℝ) 10 by simp) ht ht.1
  simp only [mul_zero,sub_zero,sub_le_iff_le_add] at l
  exact l

end Inventory
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

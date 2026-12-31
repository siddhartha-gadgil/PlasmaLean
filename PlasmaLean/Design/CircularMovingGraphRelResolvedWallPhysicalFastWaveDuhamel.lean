/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveDamping

/-! # Vanishing integrated current and the all-time free Maxwell law -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


theorem cap_integral {a b C : ℝ} {f : ℝ → MaxwellGroup.State} (h : a ≤ b)
    (k : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖-f t‖ ≤ C) :
    (∫ t in a..b, ‖f t‖) ≤ C * (b-a) := by
  have x : ∀ᵐ t ∂volume, t ∈ Ι a b → ‖‖f t‖‖ ≤ C := by
    rw [uIoc_of_le h]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp k] with t n i
    simpa only [norm_norm,norm_neg] using n i
  have g := intervalIntegral.norm_integral_le_of_norm_le_const_ae x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at g
  exact (le_abs_self _).trans g

theorem current_small (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
    (∫ t in (0:ℝ)..10, ‖r.evolution.J t‖) ≤ η := by
  let C := currentBound b Λ L
  have w : 0 ≤ C := Real.sqrt_nonneg _
  let s := min 1 (η / (2*(C+1)))
  have i : s ∈ Ioo (0:ℝ) 10 :=
    ⟨by unfold s; positivity,(min_le_left ..).trans_lt (by norm_num)⟩
  have k : C*s ≤ η/2 := by
    have x : s*(2*(C+1)) ≤ η :=
      (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (min_le_right ..)
    linarith only [i.1,x]
  have e : 0 < η/20 := by positivity
  filter_upwards [current_decay_chamber h i e] with α m K r
  have n := r.evolution.whole.timeInt.norm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b:=s) n.intervalIntegrable n.intervalIntegrable]
  have y := cap_integral (f:=r.evolution.J) i.1.le (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right i.2.le) (current_cap r))
  have z := cap_integral (f:=r.evolution.J) i.2.le (m r)
  rw [sub_zero] at y
  exact (add_le_add (y.trans k) z).trans (by nlinarith only [e,i.1])

theorem duhamel (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10) :
    ‖forced (field v d.width d.length) (fun s => -r.evolution.J s) t -
      MaxwellGroup.free t (field v d.width d.length)‖ ≤
      ∫ s in (0:ℝ)..10, ‖r.evolution.J s‖ := by
  rw [forced,← map_sub,(MaxwellGroup.free t).norm_map,interaction,add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_integral_norm i.1).trans ?_
  simp only [LinearIsometry.norm_map,norm_neg]
  exact intervalIntegral.integral_mono_interval le_rfl i.1 i.2
    (ae_of_all _ fun _ => norm_nonneg _) r.evolution.whole.timeInt.norm.intervalIntegrable

theorem all_time (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Icc (0:ℝ) 10,
    ‖forced (field v d.width d.length) (fun s => -r.evolution.J s) t -
      MaxwellGroup.free t (field v d.width d.length)‖ ≤ η := by
  filter_upwards [current_small h p] with α k K r t ht
  exact (duhamel r ht).trans (k r)

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

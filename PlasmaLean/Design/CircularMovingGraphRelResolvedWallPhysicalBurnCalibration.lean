/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnBudget

/-! # Absolute stock and preparation cost for every fixed launch -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Loaded
open Setup Stability
variable (d : Loaded b W S w Λ) {r : d.Evolution L hi α} {U : ℝ → Space → Cell}

theorem launch_floor (tr : r.Traced U) :
    21.6 * volume.real (outsideRegion v) ≤ six_heat U Λ := by
  have b : Bornology.IsBounded (outsideRegion v) :=
    v.v.dom.co.isBounded.subset subset_closure
  obtain ⟨i,e⟩ := mass_fraction d.width (expand_bounded d.length b)
  have j : ∀ᵐ z, 21.6 * fraction w (expand Λ (outsideRegion v)) z ≤ totalHeat (U 0 z) := by
    filter_upwards [d.origin_at_zero tr] with z k
    rw [← k]
    have t := trace_window (seedCell_ae (d.profile.data.seed z))
    have h := d.initial.lower z
    have m : (fun y => launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z, y)) =
        (d.profile.data.seed z).val := (d.profile.data.prepared z).profile.symm
    rw [m] at h
    have v : _ ≤ 2 * totalHeat (d.origin z) := t.2
    linarith only [v,h]
  have q := integral_mono_ae (i.const_mul 21.6) (d.all_int tr) j
  rw [integral_const_mul,e,scaled_volume d.length v.v.dom.oo.measurableSet] at q
  rw [six_heat,le_div_iff₀ (pow_pos d.length 3)]
  linarith only [q]

theorem startup (tr : r.Traced U) : Setup.Budget U Λ := by
  have vpos : 0 < volume.real (outsideRegion v) := by
    have i : (inside v).Nonempty := by
      obtain ⟨x,h⟩ := Set.range_nonempty (Forms.torusMap v.pair.R v.pair.z)
      exact ⟨x,(d.initial.protected_core.first h).1⟩
    have j : (outsideRegion v).Nonempty := i.mono (subset_closure.trans v.v.nested)
    exact ENNReal.toReal_pos (v.v.dom.oo.measure_pos volume j).ne'
      (v.v.dom.co.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨a,t,_,f⟩ := d.split_stock tr
  have e := d.thermal_eq tr
  have c := d.start_ceiling tr
  have h := ((mul_pos (by norm_num : (0:ℝ) < 21.6) vpos).trans_le (d.launch_floor tr)).trans_eq e
  refine ⟨d.number_int tr,d.stock_int tr,d.all_int tr,by linarith only [h,c],h,a,t,f,e,
    e.le.trans c,?_,?_⟩
  · rw [preparationLoss,e]
    linarith only [c]
  rw [preparationLoss]
  ring

end Loaded

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

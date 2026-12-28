/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMeasured

/-! # Unchanged gain and transport thresholds with variable fuel shares -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract
open Burn.Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open Retain

variable {a b : Reference} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- The signed balances and profile floors imply the exact residual transport budgets. -/
theorem MeasuredLedger.transport (e : SpatialErrors g a b ρ h) (l : CutBalances h) :
    FinitePulseTransport (spatialTarget g) h := by
  refine .of_profile_floors l.heat l.particles ?_ ?_
  · intro r hr t ht
    have p := (design_count_pos g hr).le
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) joule.le) p)]
    linarith only [e.thermal_floor hr ht,mul_nonneg joule.le p]
  · intro r hr t ht i
    have p := (design_count_pos g hr).le
    have pi : 0 ≤ Burn.Operating.charge i := by cases i <;> norm_num [Burn.Operating.charge]
    change ((Burn.Operating.charge i*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (mul_nonneg pi p)]
    linarith only [e.particle_floor hr ht i,p]

/-- All instantaneous limits and the deposited energy cap hold on this history. -/
theorem MeasuredLedger.limits (e : SpatialErrors g a b ρ h) (l : MeasuredLedger h) :
    PulseOperatingLimits (spatialTarget g) h := by
  constructor
  · intro r hr t ht i
    obtain ⟨d,u⟩ := e.core_floor hr ht i
    change (floorDensity i).val ≤ _ ∧ (10:ℝ) ≤ _
    constructor <;> linarith
  · intro t ht i
    change _ ≤ (22:ℝ)
    linarith only [e.edge_ceiling ht i]
  · intro t ht
    rw [l.auxiliary 1 full_cut t ht]
    exact ⟨le_rfl,le_rfl⟩
  · intro t ht i
    rw [l.fueling 1 full_cut t ht i]
    exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨p,safe,u,v,_⟩ := l.plant
    intro t ht
    rw [u,v]
    simpa only [spatialTarget,Retain.target,Burn.Operating.spec,NNReal.coe_ofNat] using safe t ht
  · intro r hr t ht
    refine ⟨?_,l.alpha.bound hr ht,(l.radiation.bound hr ht).1,l.fusion.bound hr ht,?_⟩
    · rw [l.auxiliary r hr t ht,l.auxiliary 1 full_cut t ht]
      exact ⟨le_rfl,le_rfl⟩
    · intro i
      rw [l.fueling r hr t ht i,l.fueling 1 full_cut t ht i]
      exact ⟨le_rfl,le_rfl⟩
  · intro t ht
    change _ ≤ (0:ℝ) + _
    rw [zero_add]
    apply le_of_sub_nonneg
    refine le_trans ?_ (e.reserve ht)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) joule.le)
      (design_count_pos g e.cut).le) ht.1


/-- The gain changes only through the measured electron denominator.
A 2.1 percent upper allowance suffices even at the worst yield allowed
by the two rate tolerances. Positivity follows from a profile floor. -/
theorem MeasuredLedger.gain (l : MeasuredLedger h) (e : SpatialErrors g a b ρ h)
    (budget : ((h.volume 1).species .electron).inventory 0 ≤ 1.021*g.count ρ) :
    0 < (h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10 ∧
    16 < h.fusion.total 10 / ((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10) := by
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  rw [zero_prefix (l.auxiliary 1 full_cut) ht,l.startup,add_zero]
  have p := mul_pos joule (design_count_pos g e.cut)
  have j := e.particle_floor full_cut (show (0:ℝ) ∈ I by constructor <;> norm_num) .electron
  have u : 0 < Burn.Operating.charge .electron + 0.00025 := by norm_num [Burn.Operating.charge]
  have d := mul_pos (mul_pos (by norm_num : (0:ℝ)<50) joule)
    (lt_of_lt_of_le (mul_pos u (design_count_pos g full_cut)) j)
  exact ⟨d,(lt_div_iff₀ d).mpr (by linarith only
    [p,e.yield,mul_le_mul_of_nonneg_left budget joule.le])⟩

/-- The spatial specification retains its design floors, nominal fractions,
and gain goal. Only the inventory measurements have changed. -/
theorem MeasuredLedger.performance (l : MeasuredLedger h) (e : SpatialErrors g a b ρ h)
    (budget : ((h.volume 1).species .electron).inventory 0 ≤ 1.021*g.count ρ) :
    FinitePulsePerformance (spatialTarget g) h := by
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have aux := zero_prefix (l.auxiliary 1 full_cut) ht
  obtain ⟨p,u⟩ := l.gain e budget
  exact ⟨⟨transport e l.toCutBalances,l.limits e⟩,h.startupAbsorbed.val_nonneg,aux.ge,p,
    ((lt_div_iff₀ p).mp u).le⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

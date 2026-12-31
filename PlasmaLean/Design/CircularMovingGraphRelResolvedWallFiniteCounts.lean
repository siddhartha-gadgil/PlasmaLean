/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeOrigin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupUnits

/-! # Time-zero number measurements for the all-space pulse -/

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

namespace Loaded
open LocalEnergy
variable (d : Loaded b W S w Λ) {r : d.Evolution L hi α} {U : ℝ → Space → Cell}

/-- All six shares and the per-particle heat bound can be read locally
without using any background clearance condition. -/
theorem readings (tr : r.Traced U) : ∀ᵐ a, Setup.Reading (U 0 a) := by
  filter_upwards [d.origin_at_zero tr] with a h
  rw [← h]
  exact Setup.point d.profile d.width a (d.origin_ae a)

theorem number_int (tr : r.Traced U) (i : Fin 6) :
    Integrable (fun a => rawCount (U 0 a) i) := by
  let k : ContDiffBump (0:Space) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let j : Every.Sensor := ⟨i,k,k.contDiff,k.hasCompactSupport⟩
  apply (Every.read_int tr j 0).congr
  filter_upwards with a
  rw [Every.Sensor.read_eq,rawCount]
  apply integral_congr_ae
  filter_upwards [species_ae (tr.support 0 a) i] with p h
  change k p • U 0 a (i,p) = _
  by_cases y : p ∈ closedBall (0:Space) L
  · rw [k.one_of_mem_closedBall (closedBall_subset_closedBall
      (show L ≤ |L|+1 by linarith [le_abs_self L]) y),one_smul]
  rw [h y,smul_zero]

/-- Absolute integrability of the physical number density. -/
theorem measured (tr : r.Traced U) (i : Fin 6) :
    Integrable (fun a => 10^20 * rawCount (Operation.restore U 0 a) i) :=
  (Setup.change_units_int (f:=fun z => rawCount z i) (d.number_int tr i)).const_mul _

/-- The physical launch normalization can be computed before choosing
the evolution or any scattering rates. -/
theorem count_eq (tr : r.Traced U) :
    Setup.particles U 2 = count x J ε w Λ S := by
  rw [Setup.particles,integral_const_mul,Setup.change_units (fun a => rawCount a 2),count]
  congr 2
  apply integral_congr_ae
  filter_upwards [d.origin_at_zero tr] with a h
  rw [← h]
  exact integral_congr_ae (species_ae (d.origin_ae a) 2)

theorem shares (tr : r.Traced U) (i : Fin 4) :
    Setup.particles U i.castSucc.castSucc = share i * count x J ε w Λ S := by
  have e : ∀ᵐ a, rawCount (U 0 a) i.castSucc.castSucc = share i * rawCount (U 0 a) 2 := by
    filter_upwards [d.readings tr] with a q
    fin_cases i
    · change rawCount _ 0 = (1/2:ℝ) * _
      rw [q.deuterons]
      ring
    · change rawCount _ 1 = (1/2:ℝ) * _
      rw [q.tritons]
      ring
    · change rawCount _ 2 = (1:ℝ) * _
      rw [one_mul]
    · change rawCount _ 3 = (0:ℝ) * _
      rw [q.absent _ (by norm_num), zero_mul]
  rw [← d.count_eq tr, Setup.particles_eq d.length, Setup.particles_eq d.length,
    Setup.stock, Setup.stock, integral_congr_ae e, integral_const_mul]
  ring

/-- At the all-space launch the stress trace gives a strictly positive
integrated lower bound, even if the protected volume is small. -/
theorem number_floor (tr : r.Traced U) :
    21.6 * volume.real (expand Λ (outsideRegion v)) ≤
      48.84 * ∫ z, rawCount (U 0 z) 2 := by
  have b : Bornology.IsBounded (outsideRegion v) :=
    v.v.dom.co.isBounded.subset subset_closure
  obtain ⟨j,e⟩ := Setup.mass_fraction d.width (expand_bounded d.length b)
  rw [← e,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (j.const_mul _) ((d.number_int tr 2).const_mul _)
  filter_upwards [d.origin_at_zero tr, d.readings tr] with z k m
  rw [← k] at m ⊢
  have t := Setup.trace_window (seedCell_ae (d.profile.data.seed z))
  have h := d.initial.lower z
  have j : (fun y => launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,y)) =
      (d.profile.data.seed z).val := (d.profile.data.prepared z).profile.symm
  rw [j] at h
  have g := m.stocks.trans_le m.budget
  have v : _ ≤ 2 * Setup.totalHeat (d.origin z) := t.2
  linarith only [h,v,g]

/-- Strictly positive launch electron stock for every all-space trace. -/
theorem count_pos (tr : r.Traced U) : 0 < count x J ε w Λ S := by
  have i : (inside v).Nonempty := by
    obtain ⟨x,h⟩ := Set.range_nonempty (Forms.torusMap v.pair.R v.pair.z)
    exact ⟨x,(d.initial.protected_core.first h).1⟩
  have j : (outsideRegion v).Nonempty := i.mono (subset_closure.trans v.v.nested)
  have z := ENNReal.toReal_pos (v.v.dom.oo.measure_pos volume j).ne'
    (v.v.dom.co.isBounded.subset subset_closure).measure_lt_top.ne
  have a := d.number_floor tr
  rw [Setup.scaled_volume d.length v.v.dom.oo.measurableSet] at a
  have h := mul_pos (by norm_num : (0:ℝ) < 21.6) (mul_pos (pow_pos d.length 3) z)
  have p : 0 < ∫ z, rawCount (U 0 z) 2 :=
    pos_of_mul_pos_right (h.trans_le a) (by norm_num)
  rw [← d.count_eq tr, Setup.particles, integral_const_mul,
    Setup.change_units (fun a => rawCount a 2)]
  exact mul_pos (by norm_num) (mul_pos (pow_pos light_pos 3) p)

end Loaded

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

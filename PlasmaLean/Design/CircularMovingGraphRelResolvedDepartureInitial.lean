/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactTen

/-! # Initial particles are moving and have positive lifetimes -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Departure
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree
variable {r v T : ℝ} {x : Space}

def active (t : ℝ) := {z : Book | t ∈ Icc (z first).1 (z last).1}

theorem active_meas : MeasurableSet (active t) :=
  (measurableSet_le (measurable_pi_apply first).fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply last).fst)

theorem nonzero (i : Fin 4) {p : Space} (h : p ≠ 0) : SI.speed i p ≠ 0 := by
  have n := norm_pos_iff.mpr h
  have q : 0 < Capped.shellEnergy (SI.rest i) p := by unfold Capped.shellEnergy; positivity
  exact smul_ne_zero light_pos.ne' (smul_ne_zero (inv_ne_zero q.ne') h)

theorem initial_speed (p : Gross.Tree.Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, z ∈ active 0 → 0 < ‖particleVelocity i z 0‖ := by
  let F := {s : Gross.Tree.Kinetic.State | s.2.2 = 0}
  have m : MeasurableSet F :=
    (measurableSet_singleton (0:Space)).preimage measurable_snd.snd
  have l : Gross.Tree.Kinetic.sample D y i 0 F = 0 := by
    rw [Gross.Tree.Kinetic.sample,Measure.map_apply measurable_prodMk_left m,phaseStock]
    apply withDensity_absolutelyContinuous
    have u : Prod.mk (0:ℝ) ⁻¹' F ⊆ univ ×ˢ {(0:Space)} := fun _ h => ⟨mem_univ _,h⟩
    apply measure_mono_null u
    have q : PhaseMoment.cap (y.u i).R {(0:Space)} = 0 := by
      unfold PhaseMoment.cap
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) zero_le
    rw [phaseBox,Measure.prod_prod,q,mul_zero]
  have h : Measurable (fun z => travel z 0) := recovered_meas.comp measurable_prodMk_right
  rw [← p.active 0 (by norm_num [I]),Measure.map_apply h m,Measure.restrict_apply (m.preimage h)] at l
  rw [ae_iff]
  refine measure_mono_null ?_ l
  intro z j
  obtain ⟨c,d⟩ := not_imp.mp j
  refine ⟨?_,c⟩
  by_contra b
  exact d (norm_pos_iff.mpr (nonzero i b))

theorem positive_life (p : Gross.Tree.Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, 0 < (z last).1 := by
  let F := {s : Gross.Tree.Kinetic.State | s.1 ≤ 0}
  have m : MeasurableSet F := measurableSet_le measurable_fst measurable_const
  have l : P ((fun z => z last) ⁻¹' F) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply last) m,p.removals,add_apply]
    rw [Gross.Tree.Kinetic.sample,Measure.map_apply measurable_prodMk_left m,
      show (Prod.mk (10:ℝ)) ⁻¹' F = ∅ by ext z; norm_num [F],
      measure_empty,zero_add,Gross.Tree.Kinetic.weight]
    apply withDensity_absolutelyContinuous
    have e : F ⊆ Iic (0:ℝ) ×ˢ (univ : Set Gross.Tree.PairSpace) :=
      fun _ h => ⟨h,mem_univ _⟩
    apply measure_mono_null e
    have : SFinite (phaseBox D y i) := by unfold phaseBox; infer_instance
    rw [Gross.Tree.Kinetic.box,Measure.prod_prod,Measure.restrict_apply measurableSet_Iic,
      show Iic (0:ℝ) ∩ Ioc 0 10 = ∅ by ext v; simp; grind,measure_empty,zero_mul]
  rw [ae_iff]
  exact measure_mono_null (fun _ h => le_of_not_gt h) l

end Departure

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEntry

/-! # Positive lifetime of every measured kinetic history -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


variable {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}

theorem clock_stamp (t : ℝ) : ∀ᵐ z ∂sample D y i t, z.1 = t := by
  unfold sample
  rw [ae_map_iff (f:=Prod.mk t) (measurable_const.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const)]
  exact ae_of_all _ fun _ => rfl

theorem clock_interior (d : Regular D) {g : State → ℝ} (m : Measurable g) :
    ∀ᵐ z ∂weight (box D y i 0 10) g, z.1 ∈ Ioo (0:ℝ) 10 ∧ 0 < g z := by
  have := phase_finite d y i
  have e : ∀ᵐ t : ℝ ∂volume, t ≠ 10 := by rw [ae_iff]; simp
  have j : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), t ∈ Ioo (0:ℝ) 10 := by
    filter_upwards [ae_restrict_of_ae e,ae_restrict_mem measurableSet_Ioc] with t k h
    exact ⟨h.1,lt_of_le_of_ne h.2 k⟩
  have v : ∀ᵐ z ∂box D y i 0 10, z.1 ∈ Ioo (0:ℝ) 10 :=
    Measure.quasiMeasurePreserving_fst.ae j
  apply (ae_withDensity_iff m.ennreal_ofReal).mpr
  exact v.mono fun _ h k => ⟨h,ENNReal.ofReal_ne_zero_iff.mp k⟩

theorem starts (d : Regular D) (p : Process D y i F) :
    ∀ᵐ z ∂F, (entryState z).1 = 0 ∨
      (entryState z).1 ∈ Ioo (0:ℝ) 10 ∧ 0 < signed y i (entryState z) := by
  apply ae_of_ae_map (f:=entryState) entry_meas.aemeasurable
    (p:=fun z => z.1 = 0 ∨ z.1 ∈ Ioo (0:ℝ) 10 ∧ 0 < signed y i z)
  have e : F.map entryState = _ := p.entries
  rw [e,ae_add_measure_iff]
  exact ⟨(clock_stamp _).mono (fun _ h => .inl h),
    (clock_interior d (signed_meas y i)).mono (fun _ h => .inr h)⟩

theorem finishes (d : Regular D) (p : Process D y i F) :
    ∀ᵐ z ∂F, (exitState z).1 = 10 ∨
      (exitState z).1 ∈ Ioo (0:ℝ) 10 ∧ signed y i (exitState z) < 0 := by
  apply ae_of_ae_map (f:=exitState) exit_meas.aemeasurable
    (p:=fun z => z.1 = 10 ∨ z.1 ∈ Ioo (0:ℝ) 10 ∧ signed y i z < 0)
  have e : F.map exitState = _ := p.removals
  rw [e,ae_add_measure_iff]
  exact ⟨(clock_stamp _).mono (fun _ h => .inl h),
    (clock_interior d (signed_meas y i).neg).mono
      (fun _ h => .inr ⟨h.1,neg_pos.mp h.2⟩)⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

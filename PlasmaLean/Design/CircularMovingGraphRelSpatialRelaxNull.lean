/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxTransverse

/-! # The transverse planes carry no atom of either sheet -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

variable {F : Plane → ℝ} {H b : ℝ}
open Real

theorem RegularCuts.countable (a : RegularCuts F H) (p : |b| ≤ H)
    {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    {y | y ∈ Ioc 0 (2*π) ∧ F (x,y) = b}.Countable := by
  let S := {y | y ∈ Ioc 0 (2*π) ∧ F (x,y) = b}
  refine (countable_setOfPred_isolated_right_within (s:=S)).mono ?_
  intro y h
  refine ⟨h,?_⟩
  obtain ⟨u,n,d⟩ := a (x,y) ⟨hx,Ioc_subset_Icc_self h.1⟩ (h.2.symm ▸ p)
  have m : 𝓝[S ∩ Ioi y] y ≤ 𝓝[≠] y :=
    (nhdsWithin_mono _ inter_subset_right).trans (nhdsGT_le_nhdsNE _)
  apply Filter.empty_mem_iff_bot.mp
  have e : ∀ᶠ z in 𝓝[S ∩ Ioi y] y, False := by
    filter_upwards [(d.eventually_ne (c:=b) n).filter_mono m,self_mem_nhdsWithin] with z hz hc
    exact hz hc.1.2
  exact e

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem RegularCuts.null (a : RegularCuts F H) (p : |b| ≤ H) (c : Continuous F)
    (R : ℝ) : ∀ᵐ z ∂volume.restrict (normalBox R), F z.2 ≠ b := by
  rw [normalBox_measure]
  refine (Measure.ae_prod_iff_ae_ae ((isClosed_eq (c.comp continuous_snd)
    continuous_const).isOpen_compl.measurableSet)).mpr ?_
  refine .of_forall fun _ => (Measure.ae_prod_iff_ae_ae ((isClosed_eq c
    continuous_const).isOpen_compl.measurableSet)).mpr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
  intro x hx
  have e : ∀ᵐ y : ℝ, ¬(y ∈ Ioc 0 (2*π) ∧ F (x,y) = b) := by
    rw [ae_iff]
    simpa only [not_not] using (a.countable p (Ioc_subset_Icc_self hx)).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae e] with y hy hs
  exact fun u => hs ⟨hy,u⟩

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

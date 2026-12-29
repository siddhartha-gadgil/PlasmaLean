/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConv

/-! # Adding history conditional on the launch state only -/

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


/-- The first phase point is known at every time of the large filtration. -/
def initialPhase : Enlarged → State := entryState ∘ Prod.fst

theorem initialPhase_meas : Measurable initialPhase := entry_meas.comp measurable_fst

theorem initialPhase_known (s : I) : Measurable[enlargedPast s] initialPhase := by
  have f : @Measurable Enlarged Book (enlargedPast s) (available s) Prod.fst :=
    @measurable_fst _ _ (available s) (Stochastic.triplePast s)
  exact ((current_known first).mono
    (observed_le (v:=s) (instant_first.symm ▸ s.property.1)) le_rfl).comp f

variable {Y : Type} [MeasurableSpace Y] {K : Kernel State Y} [IsMarkovKernel K]


/-- Sample the attached history using only the initial phase point.
Future path information never enters this sampling kernel. -/
def tagged (F : Measure Book) (K : Kernel State Y) :=
  enlargedLaw F ⊗ₘ K.comap initialPhase initialPhase_meas

theorem tagged_fst [IsFiniteMeasure F] :
    (tagged F K).map Prod.fst = enlargedLaw F := Measure.fst_compProd _ _

theorem tagged_finite (F : Measure Book) [IsFiniteMeasure F]
    (K : Kernel State Y) [IsMarkovKernel K] : IsFiniteMeasure (tagged F K) := by
  unfold tagged
  infer_instance

theorem tag_law [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure F]
    {r : Measure Y} [IsFiniteMeasure r] {f : Y → State} (m : Measurable f)
    (l : (enlargedLaw F).map initialPhase = r.map f) :
    ∃ K : Kernel State Y, IsMarkovKernel K ∧
      (tagged F K).map Prod.snd = r ∧ ∀ᵐ z ∂tagged F K, initialPhase z.1 = f z.2 := by
  let K := condDistrib id f r
  let a := fun z : Enlarged × Y => (initialPhase z.1,z.2)
  let j := fun y => (f y,y)
  have ha : Measurable a := (initialPhase_meas.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := m.prodMk measurable_id
  have w : (tagged F K).map a = r.map j := by
    change (enlargedLaw F ⊗ₘ K.comap initialPhase initialPhase_meas).map
      (fun z => (initialPhase z.1,z.2)) = _
    rw [pull_kernel initialPhase_meas,l]
    exact compProd_map_condDistrib m.aemeasurable measurable_id.aemeasurable
  refine ⟨K,inferInstance,?_,?_⟩
  · have h := congrArg (Measure.map Prod.snd) w
    rw [Measure.map_map measurable_snd ha,Measure.map_map measurable_snd hj] at h
    exact h.trans Measure.map_id
  have e : ∀ᵐ u ∂(tagged F K).map a, u.1 = f u.2 := by
    rw [w,ae_map_iff (p:=fun u => u.1 = f u.2) (μ:=r) hj.aemeasurable
      (measurableSet_eq_fun measurable_fst (m.comp measurable_snd))]
    exact ae_of_all _ fun _ => rfl
  exact ae_of_ae_map ha.aemeasurable e

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

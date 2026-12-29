/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchLaw

/-! # Sampling the three earlier histories from the launch phase alone -/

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


open Stochastic

namespace Launch

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I} {μ : Measure Piece}
    {f : Piece → ℝ} {E : Set (Y × Piece)} {Q : Measure (Y × Piece)}


/-- If the proposed earlier history has the required launch marginal,
one can draw it with a Markov kernel depending only on the launch
phase, preserving the full distribution on each side. -/
theorem match_prior [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure μ]
    {ν : Measure Y} [IsFiniteMeasure ν] {g : Y → State} (j : Measurable g)
    (a : μ.map Renewal.launch = ν.map g) :
    ∃ K : Kernel State Y, IsMarkovKernel K ∧ IsFiniteMeasure (roll μ K) ∧
      (roll μ K).map Prod.fst = ν ∧ (roll μ K).map Prod.snd = μ ∧
      ∀ᵐ z ∂roll μ K, g z.1 = Renewal.launch z.2 := by
  let K := condDistrib id g ν
  let Q := μ ⊗ₘ K.comap Renewal.launch launch_meas
  let u := fun z : Piece × Y => (Renewal.launch z.1,z.2)
  let b := fun y => (g y,y)
  have e : Measurable u := (launch_meas.comp measurable_fst).prodMk measurable_snd
  have k : Measurable b := j.prodMk measurable_id
  have h : Q.map u = ν.map b := by
    change (μ ⊗ₘ K.comap Renewal.launch launch_meas).map
      (fun z => (Renewal.launch z.1,z.2)) = _
    rw [pull_kernel launch_meas,a]
    exact compProd_map_condDistrib j.aemeasurable measurable_id.aemeasurable
  have r : roll μ K = Q.map Prod.swap := rfl
  refine ⟨K,inferInstance,by rw [r]; infer_instance,?_,?_,?_⟩
  · rw [r,Measure.map_map measurable_fst measurable_swap]
    have l := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd e,Measure.map_map measurable_snd k] at l
    exact l.trans Measure.map_id
  · rw [r,Measure.map_map measurable_snd measurable_swap]
    exact Measure.fst_compProd _ _
  have l : ∀ᵐ z ∂Q.map u, g z.2 = z.1 := by
    rw [h,ae_map_iff (μ:=ν) (p:=fun z => g z.2 = z.1) k.aemeasurable (measurableSet_eq_fun (j.comp measurable_snd)
      measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  rw [r,ae_map_iff (μ:=Q) (p:=fun z => g z.1 = Renewal.launch z.2)
    measurable_swap.aemeasurable (measurableSet_eq_fun
    (j.comp measurable_fst) (launch_meas.comp measurable_snd))]
  exact ae_of_ae_map e.aemeasurable l

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

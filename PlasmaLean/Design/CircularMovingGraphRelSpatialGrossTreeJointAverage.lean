/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointHeliumRecord

/-! # Averaging multipliers over the previous history -/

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

namespace Tags

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I}
    {f : Enlarged × Y → ℝ} {X Z : I → Enlarged → ℝ}


/-- The full tag is known in addition to the thermal past. -/
def past (Y : Type) [m : MeasurableSpace Y] :
    Filtration I ((inferInstance : MeasurableSpace Enlarged).prod m) :=
  ⟨fun t => (enlargedPast t).prod m,
    fun _ _ h => MeasurableSpace.prod_mono (enlargedPast.mono h) le_rfl,
    fun t => MeasurableSpace.prod_mono (enlargedPast.le t) le_rfl⟩

theorem left (Y : Type) [MeasurableSpace Y] (t : I) :
    @Measurable (Enlarged × Y) Enlarged (past Y t) (enlargedPast t) Prod.fst :=
  @measurable_fst _ _ (enlargedPast t) _

def average (K : Kernel State Y) (f : Enlarged × Y → ℝ) (z : Enlarged) :=
  ∫ y, f (z,y) ∂K (initialPhase z)

variable [IsFiniteMeasure F]

theorem preserving : MeasurePreserving Prod.fst (tagged F K) (enlargedLaw F) :=
  ⟨measurable_fst,tagged_fst⟩

theorem averaged (h : Multiplier (past Y) (tagged F K) t f) :
    Multiplier enlargedPast (enlargedLaw F) t (average K f) := by
  constructor
  · let k := K.comap initialPhase (initialPhase_known t)
    exact StronglyMeasurable.integral_kernel_prod_right
      (κ:=k) (f:=fun z y => f (z,y)) h.adapted
  obtain ⟨C,c⟩ := h.bound
  refine ⟨C,?_⟩
  unfold tagged at c
  filter_upwards [Measure.ae_ae_of_ae_compProd c] with z h
  have a : ∀ᵐ y ∂K (initialPhase z), ‖f (z,y)‖ ≤ C := h
  simpa only [average,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const a

theorem weighted (h : Multiplier (past Y) (tagged F K) t f)
    {g : Enlarged → ℝ} (a : Integrable g (enlargedLaw F)) :
    (∫ z, f z * g z.1 ∂tagged F K) = ∫ z, average K f z * g z ∂enlargedLaw F := by
  have l : Integrable (g ∘ Prod.fst) (tagged F K) :=
    (preserving.integrable_comp a.aestronglyMeasurable).mpr a
  rw [tagged,Measure.integral_compProd (f:=fun z => f z * g z.1) (h.integrable l)]
  apply integral_congr_ae
  filter_upwards with z
  exact integral_mul_const (g z) (fun y => f (z,y))

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

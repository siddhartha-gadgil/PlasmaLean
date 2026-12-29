/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartMarginals
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteEquations

/-! # Observed phase, population and filtration in the dilated laboratory clock -/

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


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

/-- The same factor multiplies the spatial coordinates and elapsed
time. The momentum coordinates are left unchanged. -/
def expand (κ : ℝ) (x : State) : State := (κ*x.1,κ • x.2.1,x.2.2)

def contract (κ : ℝ) (x : State) : State := (x.1/κ,κ⁻¹ • x.2.1,x.2.2)

theorem expand_cont (κ : ℝ) : Continuous (expand κ) := by unfold expand; fun_prop
theorem contract_cont (κ : ℝ) : Continuous (contract κ) := by unfold contract; fun_prop

theorem contract_expand (p : 0 < κ) (x : State) :
    contract κ (expand κ x) = x := by
  simp [expand,contract,p.ne',smul_smul]

theorem expand_contract (p : 0 < κ) (x : State) :
    expand κ (contract κ x) = x := by
  simp [expand,contract,p.ne',smul_smul,← mul_div_assoc]

def Duration (κ : ℝ) := Icc (0:ℝ) (κ*10)

def instantAt (p : 0 < κ) (u : Duration κ) : I :=
  ⟨u.val/κ,Dilute.clock_time p u.property⟩

theorem instant_mono (p : 0 < κ) : Monotone (instantAt p) :=
  fun _ _ l => div_le_div_of_nonneg_right l p.le

def view (p : 0 < κ) : Filtration (Duration κ) (inferInstance : MeasurableSpace Book) where
  seq u := available (instantAt p u)
  mono' _ _ l := available.mono (instant_mono p l)
  le' _ := available.le _

def phaseAt (κ : ℝ) (z : Book) (t : ℝ) := expand κ (travel z (t/κ))

theorem phase_adapted (p : 0 < κ) :
    StronglyAdapted (view p) (fun u z => phaseAt κ z u.val) :=
  fun u => ((expand_cont κ).measurable.comp
    (travel_adapted (instantAt p u)).measurable).stronglyMeasurable

/-- The normalized samples are a reversible coding of the observations
in physical units. The clock in the filtration runs in physical seconds. -/
theorem decode (p : 0 < κ) (u : Duration κ) (z : Book) :
    contract κ (phaseAt κ z u.val) = travel z (instantAt p u).val :=
  contract_expand p _

def population (κ : ℝ) (μ : Measure Book) := (κ^2).toNNReal • μ

theorem time_change (p : 0 < κ) [IsFiniteMeasure μ₀]
    {Y : I → Book → ℝ} (m : Martingale Y available μ₀) :
    Martingale (Y ∘ instantAt p) (view p) (population κ μ₀) := by
  have a : Martingale (Y ∘ instantAt p) (view p) μ₀ :=
    ⟨fun u => m.1 (instantAt p u),fun h => m.2 (instant_mono p h)⟩
  exact a.smul_measure (κ^2).toNNReal

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

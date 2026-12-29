/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCounted

/-! # Joining the complete prehistory conditionally on the injection state -/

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

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


def origin (z : Book) : State := z first

theorem origin_meas : Measurable origin := measurable_pi_apply _

def attach (μ : Measure Book) (G : Kernel State Y) :=
  μ ⊗ₘ G.comap origin origin_meas

theorem attached [IsFiniteMeasure μ₀] :
    MeasurePreserving Prod.fst (attach μ₀ G₀) μ₀ :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem finite (μ : Measure Book) [IsFiniteMeasure μ]
    (G : Kernel State Y) [IsMarkovKernel G] : IsFiniteMeasure (attach μ G) := by
  unfold attach
  infer_instance

/-- A history is attached through the observed injection coordinate.
The conditional kernel cannot use later phase observations. -/
theorem attach_law [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure μ₀]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → State} (m : Measurable f)
    (l : μ₀.map origin = ν.map f) :
    ∃ G : Kernel State Y, IsMarkovKernel G ∧ (attach μ₀ G).map Prod.snd = ν ∧
      ∀ᵐ u ∂attach μ₀ G, origin u.1 = f u.2 := by
  let G := condDistrib id f ν
  let a := fun z : Book × Y => (origin z.1,z.2)
  let j := fun y => (f y,y)
  have ha : Measurable a := (origin_meas.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := m.prodMk measurable_id
  have e : (attach μ₀ G).map a = ν.map j := by
    change (μ₀ ⊗ₘ G.comap origin origin_meas).map (fun z => (origin z.1,z.2)) = _
    rw [pull_kernel origin_meas,l]
    exact compProd_map_condDistrib m.aemeasurable measurable_id.aemeasurable
  refine ⟨G,inferInstance,?_,?_⟩
  · have h := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd ha,Measure.map_map measurable_snd hj] at h
    exact h.trans Measure.map_id
  have z : ∀ᵐ u ∂(attach μ₀ G).map a, u.1 = f u.2 := by
    rw [e,ae_map_iff (p:=fun u => u.1 = f u.2) (μ:=ν) hj.aemeasurable
      (measurableSet_eq_fun measurable_fst (m.comp measurable_snd))]
    exact ae_of_all _ fun _ => rfl
  exact ae_of_ae_map ha.aemeasurable z

def past (Y : Type) [m : MeasurableSpace Y] :
    Filtration I ((inferInstance : MeasurableSpace Book).prod m) :=
  ⟨fun t => (available t).prod m,
    fun _ _ h => MeasurableSpace.prod_mono (available.mono h) le_rfl,
    fun t => MeasurableSpace.prod_mono (available.le t) le_rfl⟩

theorem left (Y : Type) [MeasurableSpace Y] (t : I) :
    @Measurable (Book × Y) Book (past Y t) (available t) Prod.fst :=
  @measurable_fst _ _ (available t) _

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

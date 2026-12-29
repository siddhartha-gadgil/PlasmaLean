/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalMartingales

/-! # Physical mass and marginals under the common space and clock scaling -/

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

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


def scaleCount (κ : ℝ) (μ : Measure State) :=
  (κ^2).toNNReal • μ.map (expand κ)

theorem mass (κ : ℝ) (Q : Measure Run) :
    (law κ Q).real univ = κ^2 * Q.real univ := by
  rw [law,population,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (sq_nonneg κ),
    Measure.real_def,Measure.map_apply project_meas MeasurableSet.univ,preimage_univ]
  rfl

theorem phase_meas (κ t : ℝ) : Measurable (fun z => phaseAt κ z t) :=
  (expand_cont κ).measurable.comp (recovered_meas.comp measurable_prodMk_right)

theorem scaled_map (κ : ℝ) {f : Book → State} (m : Measurable f)
    (μ : Measure Book) : (population κ μ).map (fun z => expand κ (f z)) =
    scaleCount κ (μ.map f) := by
  rw [show (fun z => expand κ (f z)) = expand κ ∘ f from rfl,population,Measure.map_smul _
    ((expand_cont κ).measurable.comp m).aemeasurable,scaleCount,
    Measure.map_map (expand_cont κ).measurable m]

theorem starts (q : Complete D y i a J F U r Q) (κ : ℝ) :
    (law κ Q).map (fun z => expand κ (z first)) = scaleCount κ J := by
  rw [law,scaled_map κ (measurable_pi_apply _),q.project_start]

theorem ends (q : Complete D y i a J F U r Q) (κ : ℝ) :
    (law κ Q).map (fun z => expand κ (z last)) =
      scaleCount κ (weight (occupied D y i 0 10) a + sample D y i 10) := by
  rw [law,scaled_map κ (measurable_pi_apply _),q.project_end]

theorem conversions (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    ((law κ Q).restrict {z | endTime κ z < κ*10}).map (fun z => expand κ (z last)) =
      scaleCount κ (weight (occupied D y i 0 10) a) := by
  have v : {z | endTime κ z < κ*10} = {z : Book | (z last).1 < 10} := by
    ext
    exact mul_lt_mul_iff_right₀ p
  rw [v,law,population,Measure.restrict_smul]
  exact (scaled_map κ (measurable_pi_apply last) _).trans (congrArg _ q.project_conversion)

theorem active (q : Complete D y i a J F U r Q) (p : 0 < κ) (b : t ∈ Duration κ) :
    ((law κ Q).restrict {z | t ∈ Icc (launch κ z) (endTime κ z)}).map
      (fun z => phaseAt κ z t) = scaleCount κ (sample D y i (t/κ)) := by
  have v : {z | t ∈ Icc (launch κ z) (endTime κ z)} = visibleAt (t/κ) := by
    ext z
    exact and_congr (le_div_iff₀' p).symm (div_le_iff₀' p).symm
  rw [v,law,population,Measure.restrict_smul]
  have m : Measurable (fun z => travel z (t/κ)) := recovered_meas.comp measurable_prodMk_right
  exact (scaled_map κ m _).trans (congrArg _ (q.project_active (Dilute.clock_time p b)))

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

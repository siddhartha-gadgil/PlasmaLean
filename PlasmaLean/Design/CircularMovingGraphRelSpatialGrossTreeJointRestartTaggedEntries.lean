/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedExposure

/-! # Counting genuinely injected particles by physical time and measured region -/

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


def inlet (κ : ℝ) (z : Book) := expand κ (z first)

def admitted (κ t : ℝ) (A : Set Space) :=
  {z : Book | launch κ z ∈ Ioc 0 t ∧ (inlet κ z).2.1 ∈ A}

theorem inlet_meas (κ : ℝ) : Measurable (inlet κ) :=
  (expand_cont κ).measurable.comp (measurable_pi_apply _)

theorem admitted_count (q : Complete D y i a J F U r Q) (p : 0 < κ)
    {A : Set Space} (m : MeasurableSet A) (t : ℝ) :
    (law κ Q).real (admitted κ t (Dilute.region κ A)) =
      κ^2 * J.real {x | x.1 ∈ Ioc 0 (t/κ) ∧ x.2.1 ∈ A} := by
  let V := {x : State | x.1 ∈ Ioc 0 t ∧ x.2.1 ∈ Dilute.region κ A}
  have v : MeasurableSet V := (measurableSet_Ioc.preimage measurable_fst).inter
    ((m.preimage (Dilute.back_meas κ)).preimage measurable_snd.fst)
  have b : expand κ ⁻¹' V = {x : State | x.1 ∈ Ioc 0 (t/κ) ∧ x.2.1 ∈ A} := by
    ext x
    change (κ*x.1 ∈ Ioc 0 t ∧ κ⁻¹ • κ • x.2.1 ∈ A) ↔ _
    simp only [mem_ofPred_eq,inv_smul_smul₀ p.ne',mem_Ioc,
      mul_pos_iff_of_pos_left p,le_div_iff₀' p]
  change (law κ Q).real (inlet κ ⁻¹' V) = _
  rw [Measure.real_def,← Measure.map_apply (inlet_meas κ) v]
  have e : (law κ Q).map (inlet κ) = scaleCount κ J := starts q κ
  rw [e,scaleCount,← Measure.real_def,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (sq_nonneg κ),
    Measure.real_def,Measure.map_apply (expand_cont κ).measurable v,b]
  rfl

theorem admitted_reactions {b₀ : Calibrated}
    (q : Complete D y i a ((reactions D z b₀ P w).map (read Rel.Kernel.Local.alpha)) F U r Q)
    (p : 0 < κ) {A : Set Space} (m : MeasurableSet A) (t : ℝ) :
    (law κ Q).real (admitted κ t (Dilute.region κ A)) =
      κ^2 * (reactions D z b₀ P w).real (Joint.window (Ioc 0 (t/κ)) A) := by
  have n : MeasurableSet {x : State | x.1 ∈ Ioc 0 (t/κ) ∧ x.2.1 ∈ A} :=
    (measurableSet_Ioc.preimage measurable_fst).inter (m.preimage measurable_snd.fst)
  rw [admitted_count q p m,Measure.real_def,Measure.map_apply
    (read_meas Rel.Kernel.Local.Reaction.outlet_alpha) n]
  rfl

theorem recorded_fusion (p : 0 < κ) (h : PulseHistory 10) (u t : ℝ) :
    ((Dilute.history κ h).volume u).fusion.total t =
      Fusion.fusionEnergy * (κ^2 * (PulseEvents.count h u).total (t/κ)) := by
  change (Dilute.clock κ (h.volume u).fusion).total t = _
  rw [Dilute.clock_total p,PulseEvents.total,mul_left_comm]

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

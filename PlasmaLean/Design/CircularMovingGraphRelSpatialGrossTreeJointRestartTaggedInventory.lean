/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCensus

/-! # At every physical time the launched mass is live or has converted -/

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


theorem living_mass (q : Complete D y i a J F U r Q) (p : 0 < κ) (b : t ∈ Duration κ) :
    (law κ Q).real (living κ t) = (liveSample κ D y i t).real univ := by
  rw [← active_density q p b,Measure.real_def,Measure.real_def,
    Measure.map_apply (phase_meas κ t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  rfl

theorem left_mass (q : Complete D y i a J F U r Q) (p : 0 < κ)
    (b : t ≤ κ*10) :
    (law κ Q).real (leftBefore κ t) =
      (weight (physicalStock κ D y i) (hazard κ a)).real {x | x.1 < t} := by
  have m : MeasurableSet {x : State | x.1 < t} := measurableSet_lt measurable_fst measurable_const
  have l : outlet κ ⁻¹' {x | x.1 < t} ⊆ converted κ :=
    fun _ e => lt_of_lt_of_le e b
  rw [← outlet_density q p,Measure.real_def,Measure.real_def,
    Measure.map_apply (outlet_meas κ) m,Measure.restrict_apply ((outlet_meas κ) m),
    inter_eq_left.mpr l]
  rfl

theorem inventory (q : Complete D y i a J F U r Q) (p : 0 < κ) (b : t ∈ Duration κ) :
    (law κ Q).real (launch κ ⁻¹' Ioc 0 t) = (liveSample κ D y i t).real univ +
      (weight (physicalStock κ D y i) (hazard κ a)).real {x | x.1 < t} := by
  have := q.joined.finite
  have : IsFiniteMeasure (law κ Q) := by unfold law population; infer_instance
  rw [measureReal_congr (partition q p t),measureReal_union (live_disjoint κ t)
    (leftBefore_meas κ t),living_mass q p b,left_mass q p b.2]

/-- At the final observation the survivor mass comes from particles
with no genuine conversion. No artificial restart counts as an outlet. -/
theorem survival (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    ((law κ Q).restrict (converted κ)ᶜ).map (outlet κ) = liveSample κ D y i (κ*10) := by
  have b : κ*10 ∈ Duration κ := ⟨by positivity,le_rfl⟩
  have e : (converted κ)ᶜ =ᵐ[law κ Q] {z | κ*10 ∈ life κ z} := by
    filter_upwards [motion q p] with z h
    change ¬endTime κ z < κ*10 ↔ _
    exact ⟨fun n => ⟨h.clock.2.1.le.trans h.clock.2.2,le_of_not_gt n⟩,fun h => h.2.not_gt⟩
  rw [Measure.restrict_congr_set e,← active_density q p b]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_of_ae (population_ae κ q.projected)] with z v
  obtain ⟨h,rfl,d⟩ := v
  rw [outlet,d.project_last,projected_phase d p b,mul_div_cancel_left₀ _ p.ne',
    phase_after d.interval.2.2 d.toCoherent]

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedConversion

/-! # From tagged path exposure to the physical conversion outlet -/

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


def liveZone (κ : ℝ) := {u : Book × ℝ | u.2 ∈ life κ u.1}

def liveTime (κ : ℝ) (μ : Measure Book) :=
  (μ.prod (volume.restrict (Ioc 0 (κ*10)))).restrict (liveZone κ)

theorem launch_meas (κ : ℝ) : Measurable (launch κ) :=
  measurable_const.mul (measurable_pi_apply _).fst

theorem endTime_meas (κ : ℝ) : Measurable (endTime κ) :=
  measurable_const.mul (measurable_pi_apply _).fst

theorem liveZone_meas (κ : ℝ) : MeasurableSet (liveZone κ) :=
  (measurableSet_le ((launch_meas κ).comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd ((endTime_meas κ).comp measurable_fst))

theorem along_meas (κ : ℝ) : Measurable (Function.uncurry (phaseAt κ)) :=
  (expand_cont κ).measurable.comp (recovered_meas.comp
    (measurable_fst.prodMk (measurable_snd.div_const κ)))

theorem tagged_occupation (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    MeasurePreserving (Function.uncurry (phaseAt κ))
      (liveTime κ (law κ Q)) (physicalStock κ D y i) := by
  have := q.joined.finite
  have : IsFiniteMeasure (law κ Q) := by unfold law population; infer_instance
  have : SFinite (phaseBox (Dilute.region κ D) y i) := by unfold phaseBox; infer_instance
  refine ⟨along_meas κ,?_⟩
  ext V e
  have h := along_meas κ e
  rw [Measure.map_apply (along_meas κ) e,liveTime,Measure.restrict_apply h,
    Measure.prod_apply_symm (h.inter (liveZone_meas κ)),physicalStock,weight,
    withDensity_apply _ e,← lintegral_indicator e,box,
    lintegral_prod _ (((physicalDensity_meas κ y i).ennreal_ofReal.indicator e).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t l
  have b : t ∈ Duration κ := ⟨l.1.le,l.2⟩
  have k := congrArg (fun μ : Measure State => μ V) (active_density q p b)
  rw [Measure.map_apply (phase_meas κ t) e,Measure.restrict_apply (phase_meas κ t e),
    liveSample,Measure.map_apply measurable_prodMk_left e,scaledStock,
    withDensity_apply _ (measurable_prodMk_left e),
    ← lintegral_indicator (measurable_prodMk_left e)] at k
  exact k

def events (κ : ℝ) (a : State → ℝ) (μ : Measure Book) :=
  (liveTime κ μ).withDensity
    (fun u => ENNReal.ofReal (hazard κ a (Function.uncurry (phaseAt κ) u)))

theorem tagged_outlet (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    (events κ a (law κ Q)).map (Function.uncurry (phaseAt κ)) =
      ((law κ Q).restrict (converted κ)).map (outlet κ) := by
  rw [outlet_density q p,events,density_map _ (along_meas κ)
    (hazard_meas q.excursions.rate κ) (fun _ => rfl),(tagged_occupation q p).map_eq]
  rfl

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

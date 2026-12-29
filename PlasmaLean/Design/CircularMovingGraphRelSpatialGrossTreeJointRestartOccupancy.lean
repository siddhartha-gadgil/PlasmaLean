/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartCompensator

/-! # The auxiliary trajectories reproduce the original occupied phase measure -/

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


def current (t : ℝ) (z : Enlarged) := travel z.1 t

theorem current_meas (t : ℝ) : Measurable (current t) :=
  recovered_meas.comp (measurable_fst.prodMk measurable_const)

theorem active_aux (h : Cohort D y i a F U) (p : t ∈ I) :
    ((enlargedLaw F).restrict (startedAt t)).map (current t) =
      sample D (system y) i t := by
  let A := {z : Book | t ∈ Icc (z first).1 (z last).1}
  have m : MeasurableSet A :=
    (measurableSet_le entry_meas.fst measurable_const).inter
      (measurableSet_le measurable_const exit_meas.fst)
  have b : startedAt t =ᵐ[enlargedLaw F] Prod.fst ⁻¹' A := by
    filter_upwards [h.ends] with z k
    change (z.1 first).1 ≤ t ↔ (z.1 first).1 ≤ t ∧ t ≤ (exitState z.1).1
    rw [k,and_iff_left p.2]
  have l : Measurable (fun z : Book => travel z t) :=
    recovered_meas.comp (measurable_id.prodMk measurable_const)
  change ((enlargedLaw F).restrict (startedAt t)).map
    ((fun z => travel z t) ∘ Prod.fst) = _
  rw [Measure.restrict_congr_set b,← Measure.map_map l measurable_fst,
    ← Measure.restrict_map measurable_fst m,h.sde.projection]
  exact h.sde.active t p

theorem exposure_map (d : Regular D) (h : Cohort D y i a F U) :
    (exposure F).map state = occupied D y i 0 10 := by
  have := h.sde.finite
  have := discounted_time
  ext T m
  have j := (state_meas m).inter forward_meas
  let g := fun z => ENNReal.ofReal (discount z)
  have k : Measurable g := discount_meas.ennreal_ofReal
  rw [Measure.map_apply state_meas m,exposure,Measure.restrict_apply (state_meas m),
    Measure.prod_apply_symm j,lintegral_withDensity_eq_lintegral_mul _ survival_meas
      (measurable_measure_prodMk_right j),← discount_occupation D y i,weight,
    withDensity_apply _ m,← lintegral_indicator m,full_occupation d (system y) i (k.indicator m)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have p : t ∈ I := ⟨ht.1.le,ht.2⟩
  have e := congrArg (fun ν : Measure State => ν T) (active_aux h p)
  change ((enlargedLaw F).restrict (startedAt t)).map (current t) T = _ at e
  rw [Measure.map_apply (current_meas t) m,Measure.restrict_apply (current_meas t m)] at e
  change survival t * enlargedLaw F ((current t ⁻¹' T) ∩ startedAt t) =
    ∫⁻ z, T.indicator g z ∂sample D (system y) i t
  rw [e,lintegral_indicator m,← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (clock_stamp t)] with z l
  exact (congrArg survival l.symm).trans (survival_discount (l.symm ▸ p))

theorem acts_map (d : Regular D) (h : Cohort D y i a F U) {r : State → ℝ}
    (m : Measurable r) : (acts F r).map state = weight (occupied D y i 0 10) r := by
  rw [← exposure_map d h,weight]
  exact weighted_map _ state_meas m.ennreal_ofReal

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

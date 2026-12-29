/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTail

/-! # Recovering the precise time slices and terminal law of the original population -/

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


theorem sample_scaled (D : Set Space) (y : SI.System W) (i : Fin 4) (h : t ∈ I) :
    survival t • sample D (system y) i t = sample D y i t := by
  have m : Measurable (Prod.mk t : PairSpace → State) := measurable_const.prodMk measurable_id
  ext E j
  rw [smul_apply,smul_eq_mul,sample,sample,Measure.map_apply m j,Measure.map_apply m j,
    phaseStock,phaseStock,withDensity_apply _ (m j),withDensity_apply _ (m j),
    ← lintegral_const_mul _ (density_meas (system y) i (h:=1) contDiff_const t).ennreal_ofReal]
  rw [show phaseBox D (system y) i = phaseBox D y i from rfl]
  refine lintegral_congr fun z => ?_
  have e : survival t = ENNReal.ofReal (factor t)⁻¹ :=
    survival_discount (x:=(t,z)) h
  change survival t * ENNReal.ofReal (plasma (system y) i (t,z)) =
    ENNReal.ofReal (plasma y i (t,z))
  rw [e,← ENNReal.ofReal_mul (inv_pos.mpr (factor_pos t)).le,plasma_scaled]
  simp only [← mul_assoc,inv_mul_cancel₀ (factor_pos t).ne',one_mul]

theorem running_sample (p : Cohort D y i a F U) (h : t ∈ I) :
    ((arcs F).restrict (running t)).map (current t ∘ Prod.fst) = sample D y i t := by
  rw [← Measure.map_map (current_meas t) measurable_fst,running_map F h,
    Measure.map_smul _ (current_meas t).aemeasurable,active_aux p h,sample_scaled _ _ _ h]

theorem terminal_sample (p : Cohort D y i a F U) :
    (terminal F).map state = sample D y i 10 := by
  have h : (10:ℝ) ∈ I := ⟨by norm_num,le_rfl⟩
  have j : ∀ᵐ z ∂enlargedLaw F, z ∈ startedAt 10 := p.starts.mono fun _ e => e.2.le
  have k : (terminal F).map state = (terminal F).map (current 10 ∘ Prod.fst) := by
    apply Measure.map_congr
    suffices u : ∀ᵐ z ∂terminal F, z.2 = 10 by
      filter_upwards [u] with z b
      change travel z.1.1 z.2 = travel z.1.1 10
      rw [b]
    have := p.sde.finite
    apply ae_restrict_of_ae
    have w : ∀ᵐ t ∂survival 10 • Measure.dirac (10:ℝ), t = 10 := by
      simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae w
  rw [k,← Measure.map_map (current_meas 10) measurable_fst,terminal_parent p,
    Measure.map_smul _ (current_meas 10).aemeasurable,← Measure.restrict_eq_self_of_ae_mem j,
    active_aux p h,sample_scaled _ _ _ h]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

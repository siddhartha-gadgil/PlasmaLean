/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLaw

/-! # Spatial support and integrability of the true conduction density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

open Rel.Kernel.Local.Reaction
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The normal component on the positive radial half-space. -/
def flow (t : ℝ) (z : Space) := if 0 < z 0 then densitySI r t z 1 else 0

def axisRead : MaxwellGroup.Fiber →L[ℝ] ℝ :=
  (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).comp readE

private def weight (ε : ℝ) (p : Species.Momentum) :=
  axisRead (Species.weight masses (charges (chargeUnit ε)) p)

def weightCap (ε : ℝ) := ‖axisRead‖ * ‖charges (chargeUnit ε)‖

private theorem weight_bound (ε : ℝ) (p : Species.Momentum) : ‖weight ε p‖ ≤ weightCap ε :=
  (axisRead.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Species.weight_norm masses _ masses_pos p) (norm_nonneg _))

private theorem evaluated (he : 0 < ε) (t : ℝ) (z : Space) :
    densitySI r t z 1 = ε * electricUnit ε * integralTest (weight ε) (r.phase t z) := by
  rw [density_restore r he]
  change (ε * electricUnit ε) * axisRead (Discrepancy.Exterior.cellFlow masses
    (charges (chargeUnit ε)) (r.phase t z)) = _
  rw [Discrepancy.Exterior.cellFlow,
    ← axisRead.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul,smul_eq_mul]
  rfl

theorem flow_meas (he : 0 < ε) : Measurable (Function.uncurry (flow r)) := by
  have wc : Continuous (weight ε) := axisRead.continuous.comp
    (Species.weight_cont masses _ masses_pos)
  have c := (integralTest_lip wc.measurable
    (show 0 ≤ weightCap ε from mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (weight_bound ε)).continuous
  have m : StronglyMeasurable (fun q : ℝ × Space => r.phase q.1 q.2) :=
    r.traces.meas.comp_measurable (show Measurable (fun q : ℝ × Space =>
      (q.1,Spatial.back q.2)) by unfold Spatial.back; fun_prop)
  change Measurable (fun q : ℝ × Space => if 0 < q.2 0 then densitySI r q.1 q.2 1 else 0)
  simp only [evaluated r he]
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (measurable_const.mul (c.comp_stronglyMeasurable m).measurable) measurable_const

/-- A bound in A/m², fixed independently of scale and time. -/
def cap (ε : ℝ) (P : Parameters) (N L : ℝ) :=
  |ε * electricUnit ε| * (|phaseCap P N L| * weightCap ε)

theorem cap_nonneg (ε : ℝ) (P : Parameters) (N L : ℝ) : 0 ≤ cap ε P N L := by
  unfold cap weightCap
  positivity

theorem flow_bound (he : 0 < ε) (t : ℝ) (z : Space) :
    ‖flow r t z‖ ≤ cap ε P N L := by
  unfold flow
  split
  · rw [evaluated r he,norm_mul,cap,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have b : ‖integralTest (weight ε) (r.phase t z)‖ ≤ ‖r.phase t z‖ * weightCap ε := by
      rw [L1.norm_eq_integral_norm,← integral_mul_const]
      apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (r.phase t z)).norm.mul_const _)
      filter_upwards with p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (weight_bound _ _) (norm_nonneg _)
    exact b.trans (mul_le_mul_of_nonneg_right
      ((r.phase_bound _ _).trans (le_abs_self _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [norm_zero]
  exact cap_nonneg _ _ _ _

theorem flow_slice (he : 0 < ε) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (flow r t) ∧ (∫ z, ‖flow r t z‖) ≤
      cap ε P N L * volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  let K := cap ε P N L
  have cp : IsCompact S := collar_compact v (mul_pos light_pos pl) _
  have i : Integrable (S.indicator (fun _ => K)) :=
    (integrable_indicator_iff cp.measurableSet).mpr (integrableOn_const cp.measure_lt_top.ne)
  have b : ∀ᵐ z ∂volume, ‖flow r t z‖ ≤ S.indicator (fun _ => K) z := by
    filter_upwards [off r he ht] with z hz
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      exact flow_bound r he t z
    rw [indicator_of_notMem h]
    simp [flow,hz h]
  have j : Integrable (flow r t) :=
    i.mono' ((flow_meas r he).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable b
  refine ⟨j,(integral_mono_ae j.norm i b).trans_eq ?_⟩
  rw [integral_indicator cp.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]

theorem flow_space_time (he : 0 < ε) (pl : 0 < Λ)
    {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) :
    Integrable (Function.uncurry (flow r))
      ((volume.restrict (Ioc t u)).prod volume) := by
  have m := (flow_meas r he).aestronglyMeasurable
    (μ:= (volume.restrict (Ioc t u)).prod volume)
  have e := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := t) (b := u))
  have i (s) (hs : s ∈ Ioc t u) :=
    flow_slice r he pl (show s ∈ Icc 0 10 from ⟨ht.1.trans hs.1.le,hs.2.trans hu.2⟩)
  refine (integrable_prod_iff m).mpr ⟨e.mono (fun s hs => (i s hs).1),?_⟩
  apply (integrable_const (μ:=volume.restrict (Ioc t u)) (cap ε P N L *
    volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)))).mono'
    m.norm.integral_prod_right'
  filter_upwards [e] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (i s hs).2

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

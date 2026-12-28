/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionConservation

/-! # No net change in the carrier inventory inside the two release layers -/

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
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem count_integrable (wt : Fin 6 → ℝ) (t : ℝ) :
    Integrable (fun z => countMoment wt (r.phase t z)) := by
  suffices i : Integrable (fun z => countMoment wt (r.cells t z)) from
    i.comp_smul (inv_ne_zero light_pos.ne')
  let B := closedBall (0:Space) (Λ*R+10)
  let K := Species.μ.real (allSlots L) * ((P.A+10*N)*‖wt‖)
  have i : Integrable (B.indicator (fun _ => K)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have m : StronglyMeasurable (r.cells t) :=
    r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id)
  apply i.mono' ((moment_cont wt).comp_stronglyMeasurable m).aestronglyMeasurable
  filter_upwards with z
  by_cases b : z ∈ B
  · rw [indicator_of_mem b]
    exact integralTest_bound (φ:=fun y => wt y.1) (r.traces.box t z)
      (r.traces.support t z) (fun y _ => norm_le_pi_norm _ y.1)
  rw [indicator_of_notMem b,r.traces.spatial t z b,moment_zero,norm_zero]

theorem count_global {wt : Fin 6 → ℝ} (law : CountLaw wt) (sg : Sample.Singular L rate) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z, countMoment wt (r.phase t z)) = ∫ z, countMoment wt (r.phase 0 z) := by
  have a (u : ℝ) :
      (∫ z, countMoment wt (r.phase u z)) =
        SI.light ^ Module.finrank ℝ Space • ∫ z, countMoment wt (r.cells u z) :=
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z => countMoment wt (r.cells u z)) light_pos.le
  rw [a,a,count_conserved law r.run.whole r.traces r.run.meas sg ht]

theorem count_same (wt : Fin 6 → ℝ) {u v : Cell} (eq : Perturb.Same u v) : countMoment wt u = countMoment wt v := by
  simp only [moment_eq,eq.count]

theorem count_initial {wt : Fin 6 → ℝ} (law : CountLaw wt) :
    ∀ᵐ z, countMoment wt (r.phase 0 z) ≤ 2 := by
  have z := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at z
  filter_upwards [z] with y hy
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  unfold MeteredRun.phase
  by_cases w : y ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · by_cases i : y ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · rw [count_same wt (hy.first i),law.radial _ h]
      norm_num
    rw [count_same wt (hy.second w i),law.radial _ h]
    norm_num
  rw [hy.outside w,moment_zero]
  norm_num

theorem count_bulk {wt : Fin 6 → ℝ} (law : CountLaw wt) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
      countMoment wt (r.phase t z) = countMoment wt (r.phase 0 z) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  filter_upwards [r.phase_off ht,r.phase_off h] with z a b hz
  by_cases w : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · rw [(a hz).first i,(b hz).first i,law.radial _ ht,law.radial _ h]
    rw [(a hz).second w i,(b hz).second w i,law.radial _ ht,law.radial _ h]
  rw [(a hz).outside w,(b hz).outside w]

/-- No particles are assumed to be confined to a release layer. Instead,
subtract the unchanged carrier inventory in its complement from the
conserved global moment. The resulting bound uses only launch density. -/
theorem count_collar {wt : Fin 6 → ℝ} (law : CountLaw wt) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
    (∫ z in S, countMoment wt (r.phase t z)) = (∫ z in S, countMoment wt (r.phase 0 z)) ∧
      (∫ z in S, countMoment wt (r.phase t z)) ≤ 2 * volume.real S := by
  intro S
  have c : IsCompact S := collar_compact v (mul_pos light_pos pl) _
  have b : (∫ z in Sᶜ, countMoment wt (r.phase t z)) = ∫ z in Sᶜ, countMoment wt (r.phase 0 z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (count_bulk r law ht),
      ae_restrict_mem c.measurableSet.compl] with z f a
    exact f a
  have g := count_global r law sg ht
  rw [← integral_add_compl c.measurableSet (count_integrable r wt t),
    ← integral_add_compl c.measurableSet (count_integrable r wt 0),b] at g
  have e := add_right_cancel g
  refine ⟨e,e.le.trans ?_⟩
  have i : IntegrableOn (fun _ => (2:ℝ)) S := integrableOn_const c.measure_lt_top.ne
  refine (integral_mono_ae (count_integrable r wt 0).restrict i
    (ae_restrict_of_ae (count_initial r law))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem carriers_integrable (t : ℝ) :
    Integrable (fun z => carriers (r.phase t z)) :=
  count_integrable r carrierWeight t

theorem carriers_global (sg : Sample.Singular L rate) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z, carriers (r.phase t z)) = ∫ z, carriers (r.phase 0 z) :=
  count_global r carrier_law sg ht

theorem carriers_same {u v : Cell} (eq : Perturb.Same u v) : carriers u = carriers v :=
  count_same carrierWeight eq

theorem carriers_initial :
    ∀ᵐ z, carriers (r.phase 0 z) ≤ 2 :=
  count_initial r carrier_law

theorem carriers_bulk {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
      carriers (r.phase t z) = carriers (r.phase 0 z) :=
  count_bulk r carrier_law ht

theorem carriers_collar (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
    (∫ z in S, carriers (r.phase t z)) = (∫ z in S, carriers (r.phase 0 z)) ∧
      (∫ z in S, carriers (r.phase t z)) ≤ 2 * volume.real S :=
  count_collar r carrier_law sg pl ht

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

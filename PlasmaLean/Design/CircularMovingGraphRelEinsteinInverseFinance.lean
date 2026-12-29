/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseReserve

/-! # Charging a spatially varying measured launch stock to the full device -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey
variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




open PhotonCost

private theorem normal (S D : Set Space) (q : Space → ℝ) :
    PhotonCost.debit S q D = 6.5 * PhotonCost.debit S (fun z => q z / 6.5) D := by
  unfold PhotonCost.debit
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold photonDensity
  by_cases a : z ∈ S
  · rw [indicator_of_mem a,indicator_of_mem a]
    ring
  rw [indicator_of_notMem a,indicator_of_notMem a]
  ring

/-- Two accounting alternatives for the same radiation stock. The
first pays it within the existing absorbed budget. The second keeps
all preparation losses, charges the photons separately, and recomputes
both gain conventions and the performance criterion. -/
structure FundedProfile (d : Device τ b) (Λ ρ : ℝ) (q : Space → ℝ)
    (D : Set Space) (lab : ℝ) (h : PulseHistory 10) : Prop where
  range : ∀ z ∈ axisTube ρ Λ, q z ∈ Ioc (0:ℝ) 0.65
  total : PhotonCost.debit (axisTube ρ Λ) q D =
    10^20 * Fusion.keV * (∫ z in axisTube ρ Λ, q z)
  positive : 0 < PhotonCost.debit (axisTube ρ Λ) q D
  partition :
    let cost := PhotonCost.debit (axisTube ρ Λ) q D
    let n := ((h.volume 1).species .electron).inventory 0
    0.034*Fusion.keV*n ≤ residual n lab cost ∧
      lab + cost + residual n lab cost = (h.startupAbsorbed : ℝ)
  original : Allowance h (PhotonCost.debit (axisTube ρ Λ) q D)
  gain :
    let cost := PhotonCost.debit (axisTube ρ Λ) q D
    let g := addDebit h cost positive.le
    816.98/50.65 ≤ g.fusion.total 10 / inputAt g 10 ∧
      816.98/50.65 < (PulseEvents.literal g).fusion.total 10 / inputAt g 10

theorem Record.fund_profile (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) {q : Space → ℝ} (mq : Measurable q)
    {δ : ℝ} (sδ : δ ∈ Ioc (0:ℝ) 0.65) (seed : ∀ z ∈ axisTube ρ Λ, q z ∈ Icc δ 0.65) :
    let cost := PhotonCost.debit (axisTube ρ Λ) q (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.FundedProfile Λ ρ q (p.U 1) lab (o.history r),
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit (o.history r) cost paid.positive.le) := by
  intro cost lab
  let S := axisTube ρ Λ
  have b : Preload d Λ S (fun z => q z / 6.5) := by
    refine tube_preload tube (mq.div_const _) ?_
    intro z hz
    have y := seed z hz
    exact ⟨div_nonneg (sδ.1.le.trans y.1) (by norm_num),
      (div_le_iff₀ (by norm_num)).mpr (by linarith only [y.2])⟩
  have old := rec.prefund tube (q:=δ/6.5)
    ⟨div_pos sδ.1 (by norm_num),(div_le_iff₀ (by norm_num)).mpr (by linarith only [sδ.2])⟩
  have v := normal S (p.U 1) q
  have fin : volume (p.U 1) ≠ ⊤ :=
    (p.labels.cuts.reg 1 (Ioc_subset_Icc_self full_cut)).bd.measure_lt_top.ne
  have l := integral_mono (old.paid.integrable fin) (b.integrable fin) (by
    intro z
    unfold photonDensity
    have := kev_pos
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : z ∈ S
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact div_le_div_of_nonneg_right (seed z h).1 (by norm_num)
    rw [indicator_of_notMem h,indicator_of_notMem h])
  have pos : 0 < cost := (mul_pos (by norm_num) (old.positive.trans_le l)).trans_eq v.symm
  have orig := surcharge rec b
  have a : Allowance (o.history r) cost := by
    refine ⟨pos.le,?_,orig.paid,orig.zero_aux⟩
    change 1000*PhotonCost.debit S q (p.U 1) ≤ _
    linarith only [v,orig.ceiling]
  have g := a.gain rec.readings.margins.calibrated
  refine ⟨⟨fun z hz => ⟨sδ.1.trans_le (seed z hz).1,(seed z hz).2⟩,?_,pos,?_,a,g,
    a.gain_strict rec.readings.physical⟩,?_⟩
  · rw [v,full_debit p b,integral_div]
    ring
  · intro w n
    have j := recorded_cut rec b full_cut
    refine ⟨?_,(exact_balance _ _ _).trans rec.readings.passed.ledger.startup.symm⟩
    unfold w
    rw [v]
    exact normalized_residual j
  obtain ⟨⟨tr,op⟩,_,aux,_,_⟩ := rec.performance
  have k := a.input (t:=10) (by norm_num [Retain.I])
  refine ⟨⟨?_,?_⟩,add_nonneg a.paid.le pos.le,aux,k,?_⟩
  · obtain ⟨u,v,w,j⟩ := tr
    exact ⟨u,v,w,j⟩
  · exact ⟨op.core,op.edge,op.aux,op.fueling,op.wall,op.localInputs,op.alphaAvailable⟩
  exact (le_div_iff₀ k).mp (le_trans (by norm_num : (16:ℝ) ≤ 816.98 / 50.65) g)


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

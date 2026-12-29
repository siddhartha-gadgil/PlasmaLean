/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAllowance

/-! # The larger photon allowance paid against every measured launch -/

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

/-- Two accounting alternatives for the same radiation stock. The
first pays it within the existing absorbed budget. The second keeps
all preparation losses, charges the photons separately, and recomputes
both gain conventions and the performance criterion. -/
structure Funded (d : Device τ b) (Λ ρ q : ℝ)
    (D : Set Space) (lab : ℝ) (h : PulseHistory 10) : Prop where
  range : q ∈ Ioc (0:ℝ) 0.65
  total : PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D =
    10^20 * Fusion.keV * (volume.real (axisTube ρ Λ) * q)
  positive : 0 < PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D
  partition :
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D
    let n := ((h.volume 1).species .electron).inventory 0
    0.034*Fusion.keV*n ≤ residual n lab cost ∧
      lab + cost + residual n lab cost = (h.startupAbsorbed : ℝ)
  original : Allowance h (PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D)
  gain :
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D
    let g := addDebit h cost positive.le
    816.98/50.65 ≤ g.fusion.total 10 / inputAt g 10 ∧
      816.98/50.65 < (PulseEvents.literal g).fusion.total 10 / inputAt g 10

theorem Record.fund (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) {q : ℝ} (seed : q ∈ Ioc (0:ℝ) 0.65) :
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.Funded Λ ρ q (p.U 1) lab (o.history r),
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit (o.history r) cost paid.positive.le) := by
  intro cost lab
  have old := rec.prefund tube (q:=q/6.5)
    ⟨div_pos seed.1 (by norm_num),(div_le_iff₀ (by norm_num)).mpr (by linarith only [seed.2])⟩
  have v := debit_normalize (axisTube ρ Λ) (p.U 1) q
  have pos : 0 < cost := (mul_pos (by norm_num) old.positive).trans_eq v.symm
  have a : Allowance (o.history r) cost := by
    refine ⟨pos.le,?_,old.original.paid,old.original.zero_aux⟩
    unfold cost
    linarith only [v,old.original.ceiling]
  have g := a.gain rec.readings.margins.calibrated
  refine ⟨⟨seed,?_,pos,?_,a,g,a.gain_strict rec.readings.physical⟩,?_⟩
  · rw [v,old.total]
    ring
  · intro w n
    have j := recorded_cut rec old.paid full_cut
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

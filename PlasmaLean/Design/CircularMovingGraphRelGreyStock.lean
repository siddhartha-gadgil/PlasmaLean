/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyExchange
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostPrefix

/-! # Charge the entire outer tube once at launch -/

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

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



open PhotonCost

/-- One fixed preload convention. The radiation is already present in
the outer tube at launch. All previous preparation costs are kept. -/
structure Charged (d : Device τ b) (x : Zone d.a c 1) (Λ ρ χ : ℝ)
    (D : Set Space) (h : PulseHistory 10) : Prop where
  paid : Preload d Λ (axisTube ρ Λ) (fun _ => Grey.source x.control χ 0)
  total : PhotonCost.debit (axisTube ρ Λ) (fun _ => Grey.source x.control χ 0) D =
    10^20 * Fusion.keV * (volume.real (axisTube ρ Λ) * Grey.source x.control χ 0)
  positive : 0 < PhotonCost.debit (axisTube ρ Λ) (fun _ => Grey.source x.control χ 0) D
  original : Surcharge h (PhotonCost.debit (axisTube ρ Λ) (fun _ => Grey.source x.control χ 0) D)
  gain :
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => Grey.source x.control χ 0) D
    let g := addDebit h cost positive.le
    816.98/50.1 ≤ g.fusion.total 10 / inputAt g 10 ∧
      816.98/50.1 < (PulseEvents.literal g).fusion.total 10 / inputAt g 10

theorem Record.charged (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (pχ : 0 < χ) (pay : 32*χ ≤ 0.1) :
    d.Charged x Λ ρ χ (p.U 1) (o.history r) := by
  have seed : Grey.source x.control χ 0 ∈ Ioc (0:ℝ) (32*χ) := by
    have h := Grey.kinetic x.control (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 10)
    rw [Grey.source,mul_comm 32]
    exact ⟨mul_pos pχ (by linarith only [h.1]),
      mul_le_mul_of_nonneg_left (by linarith only [h.2]) pχ.le⟩
  have a := tube_preload tube (measurable_const (a:=Grey.source x.control χ 0))
    (fun _ _ => ⟨seed.1.le,seed.2.trans pay⟩)
  have eq := full_debit p a
  rw [setIntegral_const,smul_eq_mul] at eq
  refine ⟨a,eq,?_,surcharge rec a,revised_gain rec a⟩
  rw [eq]
  have e : volume (p.U 1) < ⊤ := (p.labels.cuts.reg 1 (Ioc_subset_Icc_self full_cut)).bd.measure_lt_top
  have fin : volume (axisTube ρ Λ) < ⊤ := by
    have incl : axisTube ρ Λ ⊆ p.U 1 := by
      rw [p.labels.cuts.last]
      have n := p.labels.cuts
      have pos := (n.inner.trans n.middle).trans n.outer
      have sub := n.sub_E (r := volume.real (PhotonCost.inner d Λ) / volume.real p.E)
        ⟨div_nonneg n.inner.le pos.le,(div_le_one pos).mpr (n.middle.trans n.outer).le⟩
      rw [PhotonCost.inner,n.first] at sub
      exact a.inside.trans sub
    exact (measure_mono incl).trans_lt e
  exact mul_pos (mul_pos (by norm_num) kev_pos)
    (mul_pos (ENNReal.toReal_pos tube.positive.ne' fin.ne) seed.1)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

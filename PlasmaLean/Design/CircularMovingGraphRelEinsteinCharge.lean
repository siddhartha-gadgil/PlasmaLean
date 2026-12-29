/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinThermal

/-! # Charging the exact modal energy at launch -/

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

/-- Keep all previous launch costs and add the chosen photon energy,
in keV per initial core electron, over the full outer tube. -/
structure Prefunded (d : Device τ b) (Λ ρ q : ℝ)
    (D : Set Space) (h : PulseHistory 10) : Prop where
  paid : Preload d Λ (axisTube ρ Λ) (fun _ => q)
  total : PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D =
    10^20 * Fusion.keV * (volume.real (axisTube ρ Λ) * q)
  positive : 0 < PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D
  original : Surcharge h (PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D)
  gain :
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) D
    let g := addDebit h cost positive.le
    816.98/50.1 ≤ g.fusion.total 10 / inputAt g 10 ∧
      816.98/50.1 < (PulseEvents.literal g).fusion.total 10 / inputAt g 10

theorem Record.prefund (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) {q : ℝ} (seed : q ∈ Ioc (0:ℝ) 0.1) :
    d.Prefunded Λ ρ q (p.U 1) (o.history r) := by
  have a := tube_preload tube (measurable_const (a:=q))
    (fun _ _ => ⟨seed.1.le,seed.2⟩)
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

theorem Record.band_charge (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) {i : ℝ} (pos : 0 < i)
    (cost : 6.02*M*i ≤ 0.1) :
    d.Prefunded Λ ρ (Brightness.source x.control i 0) (p.U 1) (o.history r) := by
  apply rec.prefund env.cone.outer
  have a : 4 ≤ M := (env.lower 0).trans (env.upper 0)
  have g := Brightness.controlled x.control env.continuous pos env.lower
  have h := g.range 0 (by norm_num)
  exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_right (by linarith only [a]) pos.le).trans cost)⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

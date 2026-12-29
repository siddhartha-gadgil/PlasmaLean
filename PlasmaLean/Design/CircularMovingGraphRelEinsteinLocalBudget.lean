/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinComfort

/-! # Local heat law with both launch conventions at moderate field -/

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

/-- On the same positive-volume interior, combine the actual spectral
and field readings, the solution along physical rays, the local thermal
ledger and the price of loading the whole outer tube at launch. -/
structure LocalBudget (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (ρ : ℝ) (m : Medium)
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (history : PulseHistory 10) : Prop where
  measured : d.DopplerTest r ρ m
  budget :
    let q := Brightness.source x.control (count d ε ρ) 0
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.Funded Λ ρ q (p.U 1) lab history,
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit history cost paid.positive.le)
  balance :
    let q := Brightness.source x.control (count d ε ρ) 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      WithReturn r.system x (m.returned q) (fun s z => x.control.C s - m.loss q s z)
        (fun _ _ => 0) t z ∧
      stock (Brightness.incidentField m q (firstMode d ε ρ) (lastMode d ε ρ) t z) =
        m.mean q t z
  transfers :
    let q := Brightness.source x.control (count d ε ρ) 0
    ∀ z ∈ axisTube (ρ/2) Λ,
      Gyro.Split x (fun t => m.loss q t z) ∧ m.loss q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.returned q t z ∧ |m.loss q t z| ≤ 24.08*count d ε ρ ∧
        0.03 < x.control.B t + m.loss q t z ∧ 7.94 < x.control.C t - m.loss q t z ∧
        (∫ n, m.exchange q t z (Grey.velocity n) ∂isotropic) = m.loss q t z

theorem Record.local_budget (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (a : SlowlyVarying ρ Λ (fun z => min (G z) (Conduction.peak d ε ρ)))
    (i : count d ε ρ ≤ 0.036) :
    d.LocalBudget r ρ (Brightness.transfer x.control (count d ε ρ) env.trimmed.continuous)
      p (o.history r) := by
  have g := rec.doppler env
  have v : 0 < count d ε ρ := modes_pos g.frequencies.1.le g.frequencies.2
  have j := fun z (hz : z ∈ axisTube (ρ/2) Λ) =>
    Brightness.reserve env.trimmed.continuous v env.trimmed.lower a hz x i
  refine ⟨g,rec.fund env.cone.outer (Brightness.allowed v x i),?_,j⟩
  intro q t ht
  have sub : axisTube (ρ/2) Λ ⊆ axisTube ρ Λ := preimage_mono
    (thickening_mono (half_le_self env.cone.outer.radius.le) _)
  filter_upwards [ae_restrict_mem env.cone.inner.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset sub (g.measured t ht)] with z hz observed
  refine ⟨⟨?_,?_⟩,Brightness.stock_agrees g.frequencies.1.le g.frequencies.2 _ _ _ _⟩
  · dsimp only
    exact le_trans (by norm_num) ((j z hz).2.2 t ht).2.2.2.1.le
  unfold Gyro.Balance
  convert x.book.thermal t ht using 1
  · rfl
  dsimp only
  rw [observed.2.1,Medium.returned,Medium.loss]
  ring


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

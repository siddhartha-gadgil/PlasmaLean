/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseLocal

/-! # A common nonflat group and charged variable photon field on the measured device -/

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




open Brightness PhotonCost

/-- All thermal and optical conclusions are local on the inner tube.
The spatially varying seed is charged over the entire outer tube.
The prescribed group shape, classical fundamental and pitch/angle
law are model inputs, without a free absorption parameter. -/
structure InverseRun (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (ρ : ℝ) (m : Medium) (q : Space → ℝ)
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (history : PulseHistory 10) : Prop where
  interior : 0 < volume (axisTube (ρ/2) Λ)
  detected : ∀ t ∈ Icc (0:ℝ) 10,
    (fun z => ‖r.system.B t z‖^2) '' axisTube ρ Λ = levels d ε ρ
  frequencies : 0 < firstMode d ε ρ ∧ firstMode d ε ρ < lastMode d ε ρ
  stock_eq : ∀ w, stock (colour d ε ρ w) = w
  launch : ∀ z ∈ axisTube ρ Λ, q z ∈ Ioo (0:ℝ) 0.64 ∧
    q z = loadFactor d ε ρ * ‖r.system.B 0 z‖ * Hue.localTemp x.control 0 ∧
    ∀ v, Tint.ray m q 0 z v = q z
  budget :
    let cost := PhotonCost.debit (axisTube ρ Λ) q (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.FundedProfile Λ ρ q (p.U 1) lab history,
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit history cost paid.positive.le)
  spectral : ∀ t ∈ Icc (0:ℝ) 10,
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), InverseReading d r.system m ε ρ t z
  transport : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube (ρ/2) Λ, ∀ v, ‖v‖ ≤ SI.light →
    Tint.ray m q t z v ∈ Ioo (0:ℝ) 0.91 ∧
    Tint.ray m q t z v = inverseRay r.system x (loadFactor d ε ρ) t z v ∧
    HasDerivAt (fun u => Tint.ray m q u (z - t • v + u • v) v)
      (m.emission t z - m.rate t z * Tint.ray m q t z v) t
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
    WithReturn r.system x (fun s y => m.rate s y * Tint.mean m q s y)
      (fun s y => x.control.C s - Tint.loss m q s y) (fun _ _ => 0) t z
  transfers : ∀ z ∈ axisTube (ρ/2) Λ,
    Gyro.Split x (fun t => Tint.loss m q t z) ∧ Tint.loss m q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.rate t z * Tint.mean m q t z ∧
        |Tint.loss m q t z| ≤ 0.7872 ∧
        0.11 < x.control.B t + Tint.loss m q t z ∧ 8.02 < x.control.C t - Tint.loss m q t z ∧
        (∫ n, m.emission t z - m.rate t z * Tint.ray m q t z (Grey.velocity n) ∂isotropic) =
          Tint.loss m q t z

theorem Record.inverse_budget (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (a : Nearby (loadFactor d ε ρ) ρ Λ (fun z => Real.sqrt (G z)))
    (i : loadFactor d ε ρ * Real.sqrt M ≤ 0.04) :
    d.InverseRun r ρ (Tint.transfer x.control (loadFactor d ε ρ) env.continuous.sqrt)
      (Tint.seed x.control (loadFactor d ε ρ) (fun z => Real.sqrt (G z))) p (o.history r) := by
  have v := load_pos env
  have w (z : Space) := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (env.upper z)) v.le).trans i
  have l := lower_root env
  have j := fun z (hz : z ∈ axisTube (ρ/2) Λ) =>
    Tint.reserve env.continuous.sqrt v l a hz (w z) x
  have u := fun z => Tint.seed_bounds x.control v l (w z)
  have b : 30*loadFactor d ε ρ ∈ Ioc (0:ℝ) 0.65 := by
    exact ⟨by positivity,by linarith only [(u 0).1,(u 0).2]⟩
  refine ⟨env.cone.inner.positive,env.detected r rec.protected_core.undisturbed,
    edges (lt_of_lt_of_le (by norm_num) env.bounds.1) env.bounds.2.1,colour_stock env,?_,
    rec.fund_profile env.cone.outer (Tint.seed_continuous x.control env.continuous.sqrt _).measurable
      b (fun z _ => ⟨(u z).1.le,by linarith only [(u z).2]⟩),
    fun _ ht => rec.inverse_reading env ht,?_,?_,j⟩
  · intro z hz
    exact ⟨⟨b.1.trans (u z).1,(u z).2⟩,rec.inverse_launch env _ hz,Tint.launch _ _ z⟩
  · intro t ht z hz v' hv
    refine ⟨Tint.ray_bounds x.control env.continuous.sqrt v l a hz (w z) ht hv,
      rec.inverse_local env _ ht hz hv,?_⟩
    simpa only [sub_add_cancel] using
      Tint.equation (Tint.transfer x.control (loadFactor d ε ρ) env.continuous.sqrt)
        (Tint.seed x.control (loadFactor d ε ρ) (fun z => Real.sqrt (G z))) t (z - t • v') v'
  intro t ht
  filter_upwards [ae_restrict_mem env.cone.inner.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.interior_sub (rec.inverse_reading env ht)]
    with z hz observed
  refine ⟨?_,?_⟩
  · dsimp only
    exact le_trans (by norm_num) ((j z hz).2.2 t ht).2.2.2.1.le
  unfold Gyro.Balance
  convert x.book.thermal t ht using 1
  · rfl
  dsimp only
  rw [observed.emission,Tint.loss]
  ring


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

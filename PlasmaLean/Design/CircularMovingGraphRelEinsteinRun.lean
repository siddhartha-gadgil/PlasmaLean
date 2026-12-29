/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinCharge

/-! # One-band transfer and the measured heat equation on the protected core -/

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




/-- The rate is fixed by the observed phase and the band endpoints.
The representative solution is local to the smaller tube. Rebuilding
a flat spectrum from its mean at every event is the grey closure. -/
structure BandRun (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s
      (fun i z => α i/z^3) d.W C Λ tol)
    (ρ M l h : ℝ) (m : Grey.Medium) : Prop where
  interior : 0 < volume (axisTube (ρ/2) Λ)
  line_exists : ∃ S, Band l h S
  controlled : Regime m (Brightness.source x.control (modes l h))
    (14*(modes l h)^2) (21.1*modes l h)
  measured : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
    BrightnessTest r.system x.control M t z ∧ gyroReading r.system t z = m.emission t z ∧
      m.rate t z = opacity (brightnessReading r.system t z) l h
  local_solution : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube (ρ/2) Λ, ∀ v, ‖v‖ ≤ SI.light →
    m.intensity (Brightness.source x.control (modes l h) 0) t z v =
      bandIntensity r.system x (modes l h) t z v
  balance :
    let q := Brightness.source x.control (modes l h) 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      WithReturn r.system x (m.returned q) (fun s z => x.control.C s - m.loss q s z)
        (fun _ _ => 0) t z ∧
      stock (Brightness.incidentField m q l h t z) = m.mean q t z ∧
      ∀ {S : ℝ → Measure ℝ}, Band l h S →
        returnPower (spectrum (r.system.B t z) S) (Brightness.incidentField m q l h t z)
          (SI.phase (r.system.u 2) t z) = m.returned q t z
  transfers :
    let q := Brightness.source x.control (modes l h) 0
    ∀ z ∈ axisTube (ρ/2) Λ,
      Gyro.Split x (fun t => m.loss q t z) ∧ m.loss q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.returned q t z ∧ |m.loss q t z| ≤ 6.02*M*modes l h ∧
        0.8 < x.control.B t + m.loss q t z ∧ 8.71 < x.control.C t - m.loss q t z ∧
        (∫ n, m.exchange q t z (Grey.velocity n) ∂isotropic) = m.loss q t z

theorem Record.band_run (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    {l h : ℝ} (n : 0 ≤ l) (u : l < h) (cost : 6.02*M*modes l h ≤ 0.1) :
    d.BandRun r ρ M l h (Brightness.transfer x.control (modes l h) env.continuous) := by
  have v := modes_pos n u
  have a := Brightness.controlled x.control env.continuous v env.lower
  refine ⟨env.cone.inner.positive,Band.exists u,a,
    fun _ ht => rec.band_read env (modes l h) ht,
    fun _ ht _ hz _ hv => rec.local_band env _ ht hz hv,?_,?_⟩
  · intro q t ht
    have sub : axisTube (ρ/2) Λ ⊆ axisTube ρ Λ := preimage_mono
      (thickening_mono (half_le_self env.cone.outer.radius.le) _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (rec.band_balance env v cost ht),
      ae_restrict_of_ae_restrict_of_subset sub (rec.band_heat env n u ht)] with z hz b
    exact ⟨hz,Brightness.stock_agrees n u _ _ _ _,b⟩
  intro q z _
  obtain ⟨split,room⟩ := Brightness.budget env.continuous v env.lower env.upper x cost z
  refine ⟨split,a.initial_loss z,?_⟩
  intro t ht
  exact ⟨mul_pos (a.positive t ht z) (Brightness.mean_positive a ht z),
    Brightness.debit x.control env.continuous v env.lower env.upper ht z,
    (room t ht).1,(room t ht).2,(a.net ht z).2⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

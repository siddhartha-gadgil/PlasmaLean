/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinWide

/-! # A single fundamental band fixed by the measured field range -/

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




def firstMode (d : Device τ b) (ε ρ : ℝ) := lowEdge (bottom d ε ρ)
def lastMode (d : Device τ b) (ε ρ : ℝ) := highEdge (Conduction.peak d ε ρ)
def count (d : Device τ b) (ε ρ : ℝ) := modes (firstMode d ε ρ) (lastMode d ε ρ)

/-- The closure uses every vacuum mode in the frequency envelope
of the fundamental. It allocates the total classical power to these
resonances and assumes flat brightness there. These assumptions are
independent of the measured kinetic equation. No linewidth or
adjustable absorption rate remains. -/
structure DopplerTest (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s
      (fun i z => α i/z^3) d.W C Λ tol) (ρ : ℝ) (m : Medium) : Prop where
  interior : 0 < volume (axisTube (ρ/2) Λ)
  detected : ∀ t ∈ Icc (0:ℝ) 10,
    (fun z => ‖r.system.B t z‖^2) '' axisTube ρ Λ = levels d ε ρ
  controls : 4 ≤ bottom d ε ρ ∧ bottom d ε ρ ≤ Conduction.peak d ε ρ
  frequencies : 0 < firstMode d ε ρ ∧ firstMode d ε ρ < lastMode d ε ρ
  amount : count d ε ρ ∈ Icc (2.28e-13 * (Real.sqrt (Conduction.peak d ε ρ))^3)
    (2.85e-13 * (Real.sqrt (Conduction.peak d ε ρ))^3)
  spectra : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube ρ Λ,
    (∃ S, Fundamental (‖r.system.B t z‖^2) S) ∧
    ∀ {S}, Fundamental (‖r.system.B t z‖^2) S → Band (firstMode d ε ρ) (lastMode d ε ρ) S
  controlled : Regime m (Brightness.source x.control (count d ε ρ))
    (14*(count d ε ρ)^2) (21.1*count d ε ρ)
  measured : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
    BrightnessTest r.system x.control (Conduction.peak d ε ρ) t z ∧
      gyroReading r.system t z = m.emission t z ∧
      m.rate t z = opacity (brightnessReading r.system t z) (firstMode d ε ρ) (lastMode d ε ρ)
  rays : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube (ρ/2) Λ, ∀ v, ‖v‖ ≤ SI.light →
    m.intensity (Brightness.source x.control (count d ε ρ) 0) t z v =
      bandIntensity r.system x (count d ε ρ) t z v
  heating :
    let q := Brightness.source x.control (count d ε ρ) 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      ∀ {S}, Fundamental (‖r.system.B t z‖^2) S →
        returnPower (spectrum (r.system.B t z) S)
          (Brightness.incidentField m q (firstMode d ε ρ) (lastMode d ε ρ) t z)
          (SI.phase (r.system.u 2) t z) = m.returned q t z

theorem Record.doppler (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) :
    d.DopplerTest r ρ
      (Brightness.transfer x.control (count d ε ρ) env.trimmed.continuous) := by
  have a : 0 < bottom d ε ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have b := env.bounds.2.1
  have g := edges a b
  have j := modes_pos g.1.le g.2
  have f {t} (ht : t ∈ Icc (0:ℝ) 10) {z} (hz : z ∈ axisTube ρ Λ) {S}
      (h : Fundamental (‖r.system.B t z‖^2) S) :
      Band (firstMode d ε ρ) (lastMode d ε ρ) S := by
    apply h.band a
    rw [← env.agrees r rec.protected_core.undisturbed t ht z hz]
    exact env.extrema hz
  refine ⟨env.cone.inner.positive,env.detected r rec.protected_core.undisturbed,
    ⟨env.bounds.1,b⟩,g,count_bounds a b,fun _ ht _ hz => ⟨Fundamental.exists _,fun h => f ht hz h⟩,
    Brightness.controlled x.control env.trimmed.continuous j env.trimmed.lower,
    fun _ ht => rec.band_read env.trimmed (count d ε ρ) ht,
    fun _ ht _ hz _ hv => rec.local_band env.trimmed _ ht hz hv,?_⟩
  intro q t ht
  filter_upwards [rec.band_heat env.trimmed g.1.le g.2 ht,
    ae_restrict_mem env.cone.outer.op.measurableSet] with z h hz S y
  exact h (f ht hz y)

theorem Record.doppler_budget (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (cap : Conduction.peak d ε ρ ≤ 140^2) :
    d.Prefunded Λ ρ (Brightness.source x.control (count d ε ρ) 0) (p.U 1) (o.history r) ∧
    d.BandRun r ρ (Conduction.peak d ε ρ) (firstMode d ε ρ) (lastMode d ε ρ)
      (Brightness.transfer x.control (count d ε ρ) env.trimmed.continuous) := by
  have a : 0 < bottom d ε ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have b := env.bounds.2.1
  have g := edges a b
  have h := affordable a b cap
  exact ⟨rec.band_charge env.trimmed (modes_pos g.1.le g.2) h,
    rec.band_run env.trimmed g.1.le g.2 h⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyStock

/-! # A funded alternative to the empty radiation experiment -/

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



/-- Properties of the transfer model on one run. The auxiliary
extension in the definition of the medium can be discarded on every
backward ray from the half-radius tube. -/
structure Illuminated (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s
      (fun i z => α i/z^3) d.W C Λ tol)
    (ρ M χ : ℝ) (m : Grey.Medium) : Prop where
  interior : 0 < volume (axisTube (ρ/2) Λ)
  controlled : Regime m (Grey.source x.control χ) (52*χ^2) (32*χ)
  measured : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
    gyroReading r.system t z = m.emission t z
  local_solution : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube (ρ/2) Λ, ∀ v, ‖v‖ ≤ SI.light →
    m.intensity (Grey.source x.control χ 0) t z v = localIntensity r.system x χ t z v
  balance :
    let q := Grey.source x.control χ 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      WithReturn r.system x (m.returned q) (fun s z => x.control.C s - m.loss q s z)
        (fun _ _ => 0) t z
  transfers :
    let q := Grey.source x.control χ 0
    ∀ z ∈ axisTube (ρ/2) Λ,
      Gyro.Split x (fun t => m.loss q t z) ∧ m.loss q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ m.returned q t z ∧ |m.loss q t z| ≤ 52*M*χ ∧
        0.8 < x.control.B t + m.loss q t z ∧ 8.71 < x.control.C t - m.loss q t z ∧
        (∫ n, m.exchange q t z (velocity n) ∂isotropic) = m.loss q t z

theorem Record.illuminated (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (cost : 52*M*χ ≤ 0.1) :
    d.Illuminated r ρ M χ (medium x.control pχ env.continuous) := by
  have a := regime x.control pχ env.continuous env.lower
  refine ⟨env.cone.inner.positive,a,fun _ h => rec.measured_grey env pχ h,
    fun _ h _ hz _ hv => rec.local_grey env pχ h hz hv,
    fun _ h => rec.with_grey env pχ cost h,?_⟩
  intro q z _
  obtain ⟨split,room⟩ := Grey.budget pχ env.continuous env.lower env.upper x cost z
  refine ⟨split,a.initial_loss z,?_⟩
  intro t ht
  exact ⟨a.returned_nonneg ht z,Grey.debit x.control pχ env.continuous env.lower env.upper ht z,
    (room t ht).1,(room t ht).2,(a.net ht z).2⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

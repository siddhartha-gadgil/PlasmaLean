/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyLocal

/-! # The observed energy balance with radiation return -/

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


namespace Grey

open Bath

def Medium.returned (m : Medium) (b t : ℝ) (z : Space) :=
  m.rate t z * m.mean b t z

theorem Regime.returned_nonneg {m : Medium} {S : ℝ → ℝ} {R L t : ℝ} (u : Regime m S R L)
    (ht : t ∈ Icc (0:ℝ) 10) (z : Space) : 0 ≤ m.returned (S 0) t z := by
  apply mul_nonneg (u.positive t ht z).le
  exact integral_nonneg (fun n => (u.intensity_bound ht z (velocity n)).1.le)

end Grey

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



/-- The extended emission equals the actual angular moment of the
electron distribution for each time, almost everywhere on the tube. -/
theorem Record.measured_grey (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ), gyroReading r.system t z =
      (medium x.control pχ env.continuous).emission t z := by
  filter_upwards [ae_restrict_mem env.cone.inner.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.cone.inner.quiet (rec.gyro_read ht)] with z hz read
  have k := env.backwards r rec.protected_core.undisturbed t ht t ⟨ht.1,le_rfl⟩ z hz 0
    (by simpa using light_pos.le)
  simp only [sub_self,zero_smul,sub_zero] at k
  rw [read,Grey.emitted x.control pχ env.continuous ht,k]

/-- With this closure the emitted energy which does not immediately
return is covered by the original cooling allowance. -/
theorem Record.with_grey (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (cost : 52*M*χ ≤ 0.1) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := medium x.control pχ env.continuous
    let seed := Grey.source x.control χ 0
    ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      WithReturn r.system x (m.returned seed) (fun s z => x.control.C s - m.loss seed s z)
        (fun _ _ => 0) t z := by
  intro m seed
  filter_upwards [rec.measured_grey env pχ ht] with z read
  have room : 8.71 < x.control.C t - m.loss seed t z :=
    ((Grey.budget pχ env.continuous env.lower env.upper x cost z).2 t ht).2
  refine ⟨by dsimp only; linarith only [room],?_⟩
  unfold Gyro.Balance
  convert x.book.thermal t ht using 1
  · rfl
  dsimp only
  change gyroReading r.system t z = m.emission t z at read
  rw [read,Medium.returned,Medium.loss]
  ring

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

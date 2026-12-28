/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetPrice

/-! # A finite startup pulse replaces the prefill on the same trajectories -/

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



theorem Record.with_boost (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (cost : 52*M*χ ≤ 0.1) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := medium x.control pχ env.continuous
    let q := Grey.source x.control χ 0
    ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      WithReturn r.system x (m.returned 0) (fun u y => x.control.C u - m.loss q u y)
        (m.boost q) t z := by
  intro m q
  filter_upwards [rec.with_grey env pχ cost ht] with z h
  refine ⟨h.1,?_⟩
  have e := h.2
  unfold Gyro.Balance at e ⊢
  convert e using 1
  dsimp only
  unfold Medium.boost Medium.loss Medium.returned
  ring

/-- The added power equals gross emission at time zero. -/
theorem Record.boost_launch (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) :
    let m := medium x.control pχ env.continuous
    ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      (∀ v, m.intensity 0 0 z v = 0) ∧
      m.boost (Grey.source x.control χ 0) 0 z = gyroReading r.system 0 z ∧
      27.6 ≤ m.boost (Grey.source x.control χ 0) 0 z := by
  intro m
  have h : (0:ℝ) ∈ Icc (0:ℝ) 10 := by norm_num
  have g : 6.9 ≤ Gyro.gross x.control 0 :=
    (Gyro.gross_eq x.control h).symm ▸ Gyro.launch x.control
  filter_upwards [rec.measured_grey env pχ h] with z hz
  have eq := (regime x.control pχ env.continuous env.lower).boost_launch z
  refine ⟨m.launch 0 z,eq.trans hz.symm,?_⟩
  change 27.6 ≤ (medium x.control pχ env.continuous).boost _ _ _
  rw [eq,Grey.emitted x.control pχ env.continuous h]
  exact (show (27.6:ℝ) = 6.9*4 by norm_num).le.trans
    (mul_le_mul g (env.lower _) (by norm_num) (by linarith only [g]))

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

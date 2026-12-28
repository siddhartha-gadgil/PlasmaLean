/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossImport

/-! # Charge all entering light to a local empty-start energy balance -/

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

variable {D : Set Space} {A : ℝ}

/-- The input to a local budget counts all incident light, including
photons previously emitted by the same control volume. No credit
is given for photons that leave. -/
def localInput {W : Set Space} {a : Preparation} {c : ℝ} (s : SI.System W)
    (x : Zone a c 1) (m : Medium) (χ t : ℝ) (D : Set Space) :=
  volume.real D * 50 + (∫ z in D, m.energyBoost (Grey.source x.control χ 0) t z) +
    directed s x χ t D false false

theorem Record.import_balance (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ) (hc : P.c = c) (hq : P.q = 0.01)
    (ht : t ∈ Retain.I) :
    let T := Dilation.back (SI.light*Λ) ⁻¹' D
    let m := medium x.control pχ env.continuous
    let q := Grey.source x.control χ 0
    materialSide r.cells d.a.p P m T q t + (∫ z in T, m.mean 0 t z) +
      directed r.system x χ t T false true + volume.real T * (50 - x.thermal 0) =
      localInput r.system x m χ t T + Rel.Q * cumulative r.cells (Operation.events d.a.p P) T t := by
  intro T m q
  obtain ⟨_,sub,reg,_⟩ := w.located env.cone.outer.radius big
  have h := observed_balance r env.cone.outer.scale (sub.trans env.cone.inner.quiet)
    hc hq reg.op.measurableSet reg.bd ht m q 0
  rw [PhotonCost.readout,compensation reg.bd ht] at h
  have u : directed r.system x χ t T false true - directed r.system x χ t T false false =
      m.outward T 0 0 t := (rec.two_sided env pχ w big ht false).1
  unfold localInput
  dsimp only [q,T,m] at h u ⊢
  linarith only [h,u]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

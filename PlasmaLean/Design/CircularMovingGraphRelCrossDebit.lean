/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossBudget

/-! # Bound the full debit including every inward crossing -/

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

theorem Record.including_imports (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ) (ht : t ∈ Retain.I)
    (cost : 2*A*(32*χ+52*χ^2)*t/(volume.real D*Λ) < 0.1 - 64*M*χ) :
    let T := Dilation.back (SI.light*Λ) ⁻¹' D
    let m := medium x.control pχ env.continuous
    localInput r.system x m χ t T ∈ Ico (volume.real T * 50) (volume.real T * 50.1) := by
  intro T m
  obtain ⟨_,_,reg,pos⟩ := w.located env.cone.outer.radius big
  have h := cost_per_volume x.control pχ env.continuous env.lower env.upper reg.bd ht
  have k := ((rec.two_sided env pχ w big ht false).2 false).1
  have lo := (le_div_iff₀ pos).mp k.1
  have hi := (div_lt_iff₀ pos).mp (k.2.trans_lt cost)
  unfold localInput
  dsimp only [T,m]
  exact ⟨by linarith only [h.1,lo],by linarith only [h.2,hi]⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

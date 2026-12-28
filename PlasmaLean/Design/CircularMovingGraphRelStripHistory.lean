/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripControl

/-! # Area-to-volume decay of net radiative export on the measured device -/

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



variable {D : Set Space} {A : ℝ}

/-- A region containing the whole quarter-radius tube. The constants
D and A are fixed in reference coordinates. This is the signed net
transport, not the full amount of energy crossing in either direction. -/
theorem Record.radiation_export (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (cost : 52*M*χ ≤ 0.1)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ) (ht : t ∈ Icc (0:ℝ) 10) :
    let E := Dilation.back (SI.light*Λ) ⁻¹' D
    axisTube (ρ/4) Λ ⊆ E ∧ E ⊆ axisTube (ρ/2) Λ ∧ 0 < volume.real E ∧
    |outflow r.system x χ t E| / volume.real E ≤ 208*A*χ^2*t/(volume.real D*Λ) ∧
    energyAt r.system x χ t E + volume.real E * (50 - x.thermal 0) =
      volume.real E * (50 + Grey.source x.control χ 0 + Rel.Q*x.s.burn t) := by
  have pρ := env.cone.outer.radius
  obtain ⟨i,j,reg,pos⟩ := w.located pρ big
  have il := rec.illuminated env pχ cost
  refine ⟨i,j,pos,?_,(rec.radiation_history env pχ cost ht reg.op.measurableSet reg.bd j).1⟩
  rw [il.outflow_eq env.cone.inner.op ht reg.op.measurableSet reg.bd j]
  exact (il.controlled.per_volume w.regular (w.reference pρ) w.positive w.layer big ht).trans_eq
    (by ring)

end Device

namespace Grey

/-- A single size suffices over the entire pulse. -/
theorem ControlVolume.negligible {D : Set Space} {ρ A χ e : ℝ}
    (w : ControlVolume ρ D A) (pρ : 0 < ρ) (he : 0 < e) :
    ∀ᶠ Λ : ℝ in atTop, 1 ≤ SI.light*Λ ∧
      ∀ t ∈ Icc (0:ℝ) 10, 208*A*χ^2*t/(volume.real D*Λ) < e := by
  have p := Aperture.volume_positive w.regular (w.reference pρ)
  filter_upwards [eventually_gt_atTop (208*A*χ^2*10/(e*volume.real D)),
    eventually_ge_atTop (1/SI.light),eventually_gt_atTop 0] with Λ h v pl
  refine ⟨(div_le_iff₀ light_pos).mp v |>.trans_eq (mul_comm _ _),?_⟩
  intro t ht
  have pa := w.positive
  refine (div_lt_iff₀ (mul_pos p pl)).mpr ?_
  have k := (div_lt_iff₀ (mul_pos he p)).mp h
  exact (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 208*A*χ^2 by positivity)).trans_lt
    (k.trans_eq (by ring))

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

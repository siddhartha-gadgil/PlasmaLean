/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxPhysical

/-! # Transport, storage and preparation on each subvolume of the measured tube -/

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

/-- Material is evaluated on the homogeneous core trajectory. All
radiative terms use actual rays and the field of the same experiment. -/
def energyAt {W : Set Space} {a : Preparation} {c : ℝ} (s : SI.System W) (x : Zone a c 1)
    (χ t : ℝ) (D : Set Space) :=
  volume.real D * (material x t + (∫ u in (0:ℝ)..t, x.control.B u)) +
    (∫ z in D, stored s x χ t z) + outflow s x χ t D +
    (∫ z in D, ∫ u in (0:ℝ)..t, x.control.C u - netEmission s x χ u z)

variable {D : Set Space}

/-- The photon stock is debited once in both versions. The original
preparation loss is preserved only by the first. The signed boundary
term also has a measurement on vanishingly thin crossing strips. -/
theorem Record.radiation_history (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (cost : 52*M*χ ≤ 0.1)
    (ht : t ∈ Icc (0:ℝ) 10) (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (sub : D ⊆ axisTube (ρ/2) Λ) :
    let q := Grey.source x.control χ 0
    let m := medium x.control pχ env.continuous
    let e := energyAt r.system x χ t D
    e + volume.real D * (50 - x.thermal 0) = volume.real D * (50 + q + Rel.Q*x.s.burn t) ∧
    e + volume.real D * reduced x q = volume.real D * (50 + Rel.Q*x.s.burn t) ∧
    Tendsto (fun h => (∫ n, m.crossing D q 0 t h n ∂isotropic)/h) (𝓝[≠] 0)
      (𝓝 (outflow r.system x χ t D)) := by
  intro q m e
  have il := rec.illuminated env pχ cost
  have k := il.outflow_eq env.cone.inner.op ht md bd sub
  have stock : (∫ z in D, stored r.system x χ t z) = ∫ z in D, m.mean q t z :=
    setIntegral_congr_fun md (fun _ hz => il.stored_eq ht (sub hz))
  have debit : (∫ z in D, ∫ u in (0:ℝ)..t, x.control.C u - netEmission r.system x χ u z) =
      ∫ z in D, ∫ u in (0:ℝ)..t, x.control.C u - m.loss q u z := by
    apply setIntegral_congr_fun md
    intro z hz
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    dsimp only
    rw [rec.net_eq env pχ cost ⟨hu.1,hu.2.trans ht.2⟩ (sub hz)]
  have eq : e = m.totalEnergy x D q t := by
    unfold e energyAt
    rw [k,stock,debit]
    rfl
  rw [eq,k]
  obtain ⟨a,b⟩ := m.volume_combined x il.controlled md bd ht
  exact ⟨a,b,m.outward_limit md bd q 0 t⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

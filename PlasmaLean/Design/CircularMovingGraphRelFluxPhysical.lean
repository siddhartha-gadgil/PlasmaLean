/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxTotal

/-! # Direct radiation measurements from the magnetic and kinetic record -/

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



/-- Energy density from the actual backward rays at a spatial point. -/
def stored {W : Set Space} {a : Preparation} {c : ℝ}
    (s : SI.System W) (x : Zone a c 1) (χ t : ℝ) (z : Space) :=
  ∫ n, localIntensity s x χ t z (velocity n) ∂isotropic

/-- Net cyclotron energy taken from the material. The continuous
power representative agrees with the observed pitch moment for
almost every point at each time. -/
def netEmission {W : Set Space} {a : Preparation} {c : ℝ}
    (s : SI.System W) (x : Zone a c 1) (χ t : ℝ) (z : Space) :=
  emitted s x t z - emitted s x t z / Grey.source x.control χ t * stored s x χ t z

/-- Net radiative export from D computed by directional differentiation
of the time integrals of the actual ray measurements. -/
def outflow {W : Set Space} {a : Preparation} {c : ℝ}
    (s : SI.System W) (x : Zone a c 1) (χ t : ℝ) (D : Set Space) :=
  ∫ z in D, ∫ n, deriv (fun h : ℝ => ∫ u in (0:ℝ)..t,
    localIntensity s x χ u (z + h • velocity n) (velocity n)) 0 ∂isotropic

variable {z : Space} {D : Set Space} {m : Grey.Medium}

theorem Illuminated.stored_eq (il : d.Illuminated r ρ M χ m) (ht : t ∈ Icc (0:ℝ) 10)
    (hz : z ∈ axisTube (ρ/2) Λ) :
    stored r.system x χ t z = m.mean (Grey.source x.control χ 0) t z := by
  apply integral_congr_ae
  filter_upwards with n
  exact (il.local_solution t ht z hz _ (velocity_norm n).le).symm

theorem Record.net_eq (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (cost : 52*M*χ ≤ 0.1)
    (ht : t ∈ Icc (0:ℝ) 10) (hz : z ∈ axisTube (ρ/2) Λ) :
    netEmission r.system x χ t z =
      (medium x.control pχ env.continuous).loss (Grey.source x.control χ 0) t z := by
  have mem : z ∈ axisTube ρ Λ := by
    simpa using env.cone.ray t ht t ⟨ht.1,le_rfl⟩ z hz 0 (by simpa using light_pos.le)
  rw [netEmission,(rec.illuminated env pχ cost).stored_eq ht hz,Medium.loss,
    Grey.emitted x.control pχ env.continuous ht,Grey.rate x.control pχ env.continuous ht,
    env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _ mem,emitted,Grey.source]

theorem Illuminated.outflow_eq (il : d.Illuminated r ρ M χ m)
    (op : IsOpen (axisTube (ρ/2) Λ)) (ht : t ∈ Icc (0:ℝ) 10)
    (md : MeasurableSet D) (bd : Bornology.IsBounded D) (sub : D ⊆ axisTube (ρ/2) Λ) :
    outflow r.system x χ t D = m.outward D (Grey.source x.control χ 0) 0 t := by
  rw [Medium.outward_eq _ md bd]
  apply setIntegral_congr_fun md
  intro y hy
  apply integral_congr_ae
  filter_upwards with n
  apply Filter.EventuallyEq.deriv_eq
  have h : Continuous (fun h : ℝ => y + h • velocity n) := by fun_prop
  filter_upwards [h.continuousAt (op.mem_nhds (by simpa using sub hy :
    y + (0:ℝ) • velocity n ∈ axisTube (ρ/2) Λ))] with h inTube
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  exact (il.local_solution s ⟨hs.1,hs.2.trans ht.2⟩ _ inTube _ (velocity_norm n).le).symm

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

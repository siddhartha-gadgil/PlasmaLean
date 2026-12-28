/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyRun

/-! # A single coefficient field for every recorded pulse at a given scale -/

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


open Conduction

variable {τ b ρ Λ M : ℝ} {d : Device τ b}

/-- Every record at this physical scale admits the same geometric
coefficient G. The source function uses the kinetic energy of its
own core. The start with no radiation is tested on the smaller tube
too. The caps are in keV and keV/s per initial electron. -/
def Radiant (d : Device τ b) (ρ Λ M : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ M G,
    ∀ {χ : ℝ} (pχ : 0 < χ), 32*χ ≤ 0.1 → 52*M*χ ≤ 0.1 →
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      d.Charged x Λ ρ χ (p.U 1) (o.history r) ∧
      d.Illuminated r ρ M χ (Grey.medium x.control pχ env.continuous) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
        (q : Radiation.Rays Ω ν) (X H : ℝ → Space → ℝ),
        ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
          H t z ≤ 1 ∧ WithReturn r.system x (Radiation.absorbed q (emitted r.system x)) X H t z

theorem radiant (target : 2 < magneticUnit Gyro.epsVac * (d.l/2))
    {G : Space → ℝ} (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G) :
    d.Radiant ρ Λ M := by
  refine ⟨G,env,?_⟩
  intro χ pχ pay rate c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec
  refine ⟨rec.charged env.cone.outer pχ pay,rec.illuminated env pχ rate,?_⟩
  intro Ω _ ν q X H
  exact rec.dark env.cone.inner Gyro.eps_pos target q X H

/-- One coefficient χ can be chosen before the scale, perturbations,
lists of settings and runs. -/
theorem radiant_family (target : 2 < magneticUnit Gyro.epsVac * (d.l/2))
    (tubes : ∀ᶠ Λ in atTop, MagneticTube d ρ Λ) :
    ∃ M : ℝ, 4 ≤ M ∧
      (∀ A E : ℝ, 0 < A → 0 < E → ∀ᶠ χ : ℝ in 𝓝[>] 0,
        0 < χ ∧ 32*χ < min A 0.1 ∧ 52*M*χ < min E 0.1) ∧
      ∀ᶠ Λ in atTop, d.Radiant ρ Λ M := by
  obtain ⟨M,pm,a⟩ := magnetic_envelope Gyro.eps_pos target tubes
  refine ⟨M,pm,fun _ _ ha he =>
    Grey.small (lt_min ha (by norm_num)) (lt_min he (by norm_num)),?_⟩
  filter_upwards [a] with Λ e
  obtain ⟨_,env⟩ := e
  exact radiant target env

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

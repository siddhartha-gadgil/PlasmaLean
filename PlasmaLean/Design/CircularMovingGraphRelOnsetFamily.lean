/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetReadout

/-! # An empty launch with measured power and the same material history -/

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


open Grey PhotonCost

/-- Both heat and performance use the same auxiliary history. Heat
equilibrium is local to the inner tube. Gain accounts for all the
power supplied there. The uniform auxiliary cap is raised explicitly. -/
def Assisted (d : Device τ b) (ρ Λ M : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ M G,
    ∀ {χ : ℝ} (pχ : 0 < χ), 64*M*χ ≤ 0.1 →
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →

      let m := medium x.control pχ env.continuous
      let q := Grey.source x.control χ 0
      let S := axisTube (ρ/2) Λ
      let a := Booster.aux env pχ x.control p.U
      let h := Booster.revise (o.history r) a
      FinitePulsePerformance (Booster.spec p.labels.cuts.geometry
        (Booster.peak S (32*M))) h ∧
      816.98/50.1 ≤ h.fusion.total 10 / inputAt h 10 ∧
      816.98/50.1 < (PulseEvents.literal h).fusion.total 10 / inputAt h 10 ∧
      (∀ᵐ z ∂volume.restrict S, (∀ v, m.intensity 0 0 z v = 0) ∧
        m.boost q 0 z = gyroReading r.system 0 z ∧ 27.6 ≤ m.boost q 0 z) ∧
      ∀ t ∈ Retain.I,
        (∀ᵐ z ∂volume.restrict S, WithReturn r.system x (m.returned 0)
          (fun u y => x.control.C u - m.loss q u y) (m.boost q) t z) ∧
        (∀ z ∈ S, m.boost q t z ∈ Icc 0 (32*M*Real.exp (-(1/(2*χ)*t))) ∧
          m.energyBoost q t z ∈ Icc 0 (64*M*χ) ∧ ∀ v, ‖v‖ ≤ SI.light →
            0 ≤ m.intensity 0 t z v ∧ m.intensity 0 t z v = coldIntensity r.system x χ t z v) ∧
        ∀ u ∈ Icc (0:ℝ) 1, let D := p.U u ∩ S
          10^20 * Fusion.keV *
            (m.assistedEnergy x D q t + volume.real D * (50 - x.thermal 0)) =
            10^20 * Fusion.keV * (volume.real D * (50 + Rel.Q*x.s.burn t)) + (a u).total t

theorem Radiant.assisted (hr : d.Radiant ρ Λ M) : d.Assisted ρ Λ M := by
  obtain ⟨G,env,_⟩ := hr
  refine ⟨G,env,?_⟩
  intro χ pχ cost c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec
    m q S a h
  have pm : 0 < M := lt_of_lt_of_le (by norm_num) ((env.lower 0).trans (env.upper 0))
  have budget : 52*M*χ ≤ 0.1 := by linarith only [cost,mul_pos pm pχ]
  obtain ⟨op,g,g'⟩ := rec.boost_performance env pχ cost
  refine ⟨op,g,g',rec.boost_launch env pχ,?_⟩
  intro t ht
  refine ⟨rec.with_boost env pχ budget ht,?_,fun u hu => (boost_meter env pχ p ht hu).1⟩
  intro z hz
  refine ⟨boost_rate x.control pχ env.continuous env.lower env.upper ht z,
    boost_cost x.control pχ env.continuous env.lower env.upper ht z,?_⟩
  intro v hv
  exact ⟨(regime x.control pχ env.continuous env.lower).empty_nonneg ht z v,
    rec.cold_intensity env pχ ht hz hv⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

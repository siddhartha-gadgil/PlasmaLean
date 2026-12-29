/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseRun

/-! # Conditional ten-second inverse-frequency test for a reference design -/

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

open Bath.Burn.Rel.Einstein Grey

open Conduction Brightness

variable {τ b ρ Λ M : ℝ} {d : Device τ b}

/-- For a fixed shape the band and stock factor are common to every
record. At every large scale a single continuous magnetic envelope
works for the entire family of records. -/
def InverseScenarios (d : Device τ b) (ρ Λ : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ (Conduction.peak d Gyro.epsVac ρ) G,
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      let n := loadFactor d Gyro.epsVac ρ
      let m := Tint.transfer x.control n env.continuous.sqrt
      let q := Tint.seed x.control n (fun z => Real.sqrt (G z))
      d.InverseRun r ρ m q p (o.history r)

theorem eventually_inverse (d : Device τ b) (ρ : ℝ)
    (i : loadFactor d Gyro.epsVac ρ * Real.sqrt (Conduction.peak d Gyro.epsVac ρ) ≤ 0.04) :
    ∀ᶠ Λ in atTop, ∀ M, d.Bands ρ Λ M → d.InverseScenarios ρ Λ := by
  by_cases u : 0 < loadFactor d Gyro.epsVac ρ
  · filter_upwards [eventually_nearby d Gyro.epsVac ρ u] with Λ a M h
    obtain ⟨G,env,_⟩ := h
    refine ⟨_,env.trimmed,?_⟩
    intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec n m q
    exact rec.inverse_budget env.trimmed (a env.trimmed) i
  filter_upwards with Λ M h
  obtain ⟨_,env,_⟩ := h
  exact False.elim (u (load_pos env))

theorem eventually_inverse_cap (d : Device τ b) (ρ : ℝ)
    (cap : Conduction.peak d Gyro.epsVac ρ ≤ 5300^2) :
    ∀ᶠ Λ in atTop, ∀ M, d.Bands ρ Λ M → d.InverseScenarios ρ Λ := by
  by_cases u : ∃ Λ M, d.Bands ρ Λ M
  · obtain ⟨_,_,_,env,_⟩ := u
    exact eventually_inverse d ρ (Hue.affordable (lt_of_lt_of_le (by norm_num) env.bounds.1)
      env.bounds.2.1 cap)
  filter_upwards with Λ M h
  exact False.elim (u ⟨Λ,M,h⟩)


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

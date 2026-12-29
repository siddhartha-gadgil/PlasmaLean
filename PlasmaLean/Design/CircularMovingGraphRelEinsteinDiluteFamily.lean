/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteRun

/-! # Uniform dilution for the measured inverse-frequency model -/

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
def DiluteScenarios (d : Device τ b) (a ρ Λ : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ (Conduction.peak d Gyro.epsVac ρ) G,
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      let n := loadFactor d Gyro.epsVac ρ/a
      let m := Tint.transfer x.control n env.continuous.sqrt
      let q := Tint.seed x.control n (fun z => Real.sqrt (G z))
      d.DiluteRun a r ρ m q p (o.history r)

theorem dilute_above (d : Device τ b) (ρ : ℝ) {a : ℝ} (ha : 0 < a)
    (large : 25 * (loadFactor d Gyro.epsVac ρ * Real.sqrt (Conduction.peak d Gyro.epsVac ρ)) ≤ a) :
    ∀ᶠ Λ in atTop, ∀ M, d.Bands ρ Λ M → d.DiluteScenarios a ρ Λ := by
  have i : loadFactor d Gyro.epsVac ρ / a * Real.sqrt (Conduction.peak d Gyro.epsVac ρ) ≤ 0.04 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith only [large]
  by_cases u : 0 < loadFactor d Gyro.epsVac ρ
  · filter_upwards [eventually_nearby d Gyro.epsVac ρ (div_pos u ha)] with Λ k M h
    obtain ⟨G,env,_⟩ := h
    refine ⟨_,env.trimmed,?_⟩
    intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec n m q
    exact rec.dilute_budget ha env.trimmed (k env.trimmed) i
  filter_upwards with Λ M h
  obtain ⟨_,env,_⟩ := h
  exact False.elim (u (load_pos env))

/-- There is no upper field restriction on the reference geometry in
this model. The order of limits is essential: first choose a single
density and time scale, then choose the device scale large enough for
the spatial error along rays. -/
theorem eventually_dilute (d : Device τ b) (ρ : ℝ) :
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧ ∀ᶠ Λ in atTop, ∀ M, d.Bands ρ Λ M → d.DiluteScenarios a ρ Λ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (25 * (loadFactor d Gyro.epsVac ρ * Real.sqrt (Conduction.peak d Gyro.epsVac ρ)))]
    with a h v
  exact ⟨h,d.dilute_above ρ (zero_lt_one.trans_le h) v⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinCanonical

/-! # Common frequency test at all settings of a measured device -/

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

open Conduction

variable {τ b ρ Λ M : ℝ} {d : Device τ b}

/-- The same band works for every pulse on this reference shape
and tube. The 140 T condition is only sufficient and is not an
existence assertion at moderate field. -/
def FundamentalScenarios (d : Device τ b) (ρ Λ : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ (Conduction.peak d Gyro.epsVac ρ) G,
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      let i := count d Gyro.epsVac ρ
      let m := Brightness.transfer x.control i env.continuous
      d.DopplerTest r ρ m ∧
      (Conduction.peak d Gyro.epsVac ρ ≤ 140^2 →
        d.Prefunded Λ ρ (Brightness.source x.control i 0) (p.U 1) (o.history r) ∧
        d.BandRun r ρ (Conduction.peak d Gyro.epsVac ρ)
          (firstMode d Gyro.epsVac ρ) (lastMode d Gyro.epsVac ρ) m) ∧
      (4000 < magneticUnit Gyro.epsVac * (d.l/2) →
        Excluded r.system x (axisTube (ρ/2) Λ) (firstMode d Gyro.epsVac ρ)
          (lastMode d Gyro.epsVac ρ))

theorem Bands.fundamental (h : d.Bands ρ Λ M) : d.FundamentalScenarios ρ Λ := by
  obtain ⟨G,env,_⟩ := h
  refine ⟨_,env.trimmed,?_⟩
  intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec i m
  exact ⟨rec.doppler env,rec.doppler_budget env,rec.large_fundamental env Gyro.eps_pos⟩

end Device

open Conduction

/-- At arbitrarily large chosen field scales the same records that
pass the adjustable-opacity test fail the low-stock test for the
common fundamental band. Both statements concern model closures.
Neither excludes other occupied spectra. -/
theorem ten_second_fundamental (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        4000 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            (∀ A E : ℝ, 0 < A → 0 < E → ∀ᶠ χ : ℝ in 𝓝[>] 0,
              0 < χ ∧ 32*χ < min A 0.1 ∧ 52*F*χ < min E 0.1) ∧
            ∀ᶠ Λ in atTop, d.Radiant σ Λ F ∧ d.Bands σ Λ F ∧
              d.FundamentalScenarios σ Λ := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := ten_second_bands τ b pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,_,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,o⟩ :=
    choose η pη (max M (8000/magneticUnit Gyro.epsVac))
  obtain ⟨big,v⟩ := max_lt_iff.mp big
  have z : 4000 < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive Gyro.eps_pos)).mp v]
  exact ⟨d,ea,big,large,z,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,
    o.mono fun _ k => ⟨k.1,k.2,k.2.fundamental⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

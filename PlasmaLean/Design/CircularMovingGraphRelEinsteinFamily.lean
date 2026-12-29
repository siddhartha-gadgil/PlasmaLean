/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRun

/-! # Common measured response and band-dependent transfer for every chosen run -/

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

/-- The brightness and the critical temperature are unconditional
moments of the record. Funding and heat compatibility are stated
separately, for bands obeying the explicit bound on the mode count. -/
def Bands (d : Device τ b) (ρ Λ M : ℝ) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ M G,
    0 < volume (axisTube ρ Λ) ∧
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      (∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
        BrightnessTest r.system x.control M t z) ∧
      ∀ l h : ℝ, 0 ≤ l → l < h → 6.02*M*modes l h ≤ 0.1 →
        d.Prefunded Λ ρ (Brightness.source x.control (modes l h) 0) (p.U 1) (o.history r) ∧
        d.BandRun r ρ M l h (Brightness.transfer x.control (modes l h) env.continuous)

theorem Radiant.bands (a : d.Radiant ρ Λ M) : d.Bands ρ Λ M := by
  obtain ⟨G,env,_⟩ := a
  refine ⟨G,env,env.cone.outer.positive,?_⟩
  intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec
  refine ⟨fun _ ht => rec.brightness env ht,?_⟩
  intro l h n u cost
  exact ⟨rec.band_charge env (modes_pos n u) cost,rec.band_run env n u cost⟩

/-- Narrowing an interval can meet the mathematical mode condition.
Keeping all the power in such an interval is an additional spectral
hypothesis. No measured linewidth follows from this argument. -/
theorem narrow (M l : ℝ) :
    ∀ᶠ h in 𝓝[>] l, l < h ∧ 6.02*M*modes l h ≤ 0.1 := by
  have a : Continuous (fun h => 6.02*M*modes l h) := by unfold modes; fun_prop
  have z : ∀ᶠ h in 𝓝 l, 6.02*M*modes l h < 0.1 :=
    a.continuousAt.eventually (gt_mem_nhds (by simp [modes]; norm_num))
  filter_upwards [eventually_mem_nhdsWithin,z.filter_mono nhdsWithin_le_nhds] with h m n
  exact ⟨m,n.le⟩

end Device

open Conduction

theorem ten_second_bands (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            (∀ A E : ℝ, 0 < A → 0 < E → ∀ᶠ χ : ℝ in 𝓝[>] 0,
              0 < χ ∧ 32*χ < min A 0.1 ∧ 52*F*χ < min E 0.1) ∧
            ∀ᶠ Λ in atTop, d.Radiant σ Λ F ∧ d.Bands σ Λ F := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := ten_second_grey τ b pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,o⟩ := choose η pη M
  exact ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,
    o.mono fun _ k => ⟨k,k.bands⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinUniformPrice

/-! # The high-amplitude branch against variable frequency and angular profiles -/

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

open Conduction Radial
variable {τ b ρ Λ M W A U : ℝ} {d : Device τ b}

/-- The mass ceiling is in unit-field normalized angular coordinates.
It is shared across experiments. No fixed choice of brightness, line
shape, or angular measure enters this assertion. -/
def AngularScenarios (d : Device τ b) (ρ Λ W : ℝ) : Prop :=
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, d.Record p o draw E₀ B₀ Z F r →
      UniformExclusion r.system x (axisTube (ρ/2) Λ) W

theorem Bands.angular (h : d.Bands ρ Λ M) (g : Gradient d.a.p A) (nw : 0 ≤ W)
    (pu : 20 ≤ U) (high : U < magneticUnit Gyro.epsVac * (d.l/2))
    (price : 8.4e22*A*W*0.65 ≤ 6.8*U^3) : d.AngularScenarios ρ Λ W := by
  obtain ⟨_,env,_⟩ := h
  intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw rec
  exact rec.uniform_exclusion env Gyro.eps_pos g nw pu high price

end Device

open Conduction Bath.Burn.Rel.Einstein

/-- Uniformity over the angular closure is a consequence of the
fixed launch preparation. This result concerns the formal classical
law even at amplitudes where it ceases to be physically applicable. -/
theorem ten_second_angular (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η W : ℝ, 0 < η → 0 ≤ W → ∀ M : ℝ, ∃ d : Device τ b,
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
              d.FundamentalScenarios σ Λ ∧ d.AngularScenarios σ Λ W := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := ten_second_fundamental τ b pt pb
  obtain ⟨A,c⟩ := Radial.gradient a.p
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η W pη nw M
  have grow : Tendsto (fun z : ℝ => 6.8 * z^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop (by norm_num)
  obtain ⟨Z,pz,price⟩ := ((eventually_ge_atTop (20:ℝ)).and
    (grow.eventually (eventually_ge_atTop (8.4e22*A*W*0.65)))).exists
  obtain ⟨d,ea,big,large,z,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,o⟩ :=
    choose η pη (max M (2*Z/magneticUnit Gyro.epsVac))
  obtain ⟨big,v⟩ := max_lt_iff.mp big
  have high : Z < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive Gyro.eps_pos)).mp v]
  have ga : Radial.Gradient d.a.p A := ea.symm ▸ c
  exact ⟨d,ea,big,large,z,full,ten,burn,n,g,e,sync,σ,pσ,j,F,y,s,
    o.mono fun _ k => ⟨k.1,k.2.1,k.2.2,k.2.1.angular ga nw pz high price⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureFamily

/-! # Physical observer fixed before all six scattering coefficients -/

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

open Conduction Conduction.PlanarResponse.Opening



open Stability.Peak

open Rel.Kernel.Local.Reaction (commonParameters)

/-- One literal sensor and one spatial radius across all zone profiles
and every box of angular rates. The solver threshold may grow with the box. -/
def Stability.Peak.FixedAperture {τ b C : ℝ} (d : Device τ b)
    (ε width η γ : ℝ) (pc : 0 ≤ C) (P₀ N X A : ℝ) (s : Sensors) :=
  ∃ R > 0, ∀ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, P₀ < L ∧
    ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    ∀ θ, Stability.Fits d.v θ → ∀ minD e b' z f ξ : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < ξ →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop, d.RateWitnesses x y ε θ width η γ α
        (commonParameters x.fit pc) P₀ R N P₀ L s Λ minD e b' z f ξ σ X A

theorem Stability.Peak.CommonApertures.fixed {τ b C ε width η γ P₀ N X A D : ℝ}
    {d : Device τ b} {pc : 0 ≤ C} {common : KineticFamily d.a pc P₀ N}
    (h : CommonApertures d ε width η γ pc P₀ N X A common)
    (p : 0 ≤ C+10*N) (hd : Collision.A+7000 ≤ D) (a : A ≤ D) :
    FixedAperture d ε width η γ pc P₀ N X A (Sensors.radial _ p D hd) := by
  obtain ⟨R,pr,r⟩ := h
  refine ⟨R,pr,fun M₀ => ?_⟩
  filter_upwards [r M₀] with L q
  refine ⟨q.1,?_⟩
  intro c x y α pos ceil θ fit minD e b' z f ξ pe pb pz pf pξ
  obtain ⟨σ,pσ,g⟩ := (q.2 x y α pos ceil).2 θ fit minD e b' z f ξ pe pb pz pf pξ
  exact ⟨σ,pσ,g.mono fun _ w => w D a hd⟩

/-- The complete aperture is fixed before the winding and the rates.
On the same device, it handles the full launch and survey tests even
when every scattering coefficient vanishes. -/
theorem ten_second_fixed_aperture (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∃ C : ℝ, ∃ pc : 0 < C, ∃ P₀ > 0, ∃ N ≥ 0,
    ∀ ε > (0:ℝ), ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ P₀ X ∧
    ∃ p : 0 ≤ C+10*N,
    let D := max A (Collision.A+7000)
    let s := Sensors.radial _ p D (le_max_right ..)
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.UnifiedSurveys ε width η γ ∧
      (∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
        Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y ε d.v d.H) ∧
      FixedAperture d ε width η γ pc.le P₀ N X A s ∧
      ∃ common : KineticFamily d.a pc.le P₀ N,
        CommonReadings d ε width η γ pc.le P₀ N X A common ∧
        CommonApertures d ε width η γ pc.le P₀ N X A common := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,g⟩ := ten_second_common_family τ b pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,?_⟩
  intro ε he
  obtain ⟨X,px,A,pa,eq,h⟩ := g ε he
  have p : 0 ≤ C+10*N := by positivity
  refine ⟨X,px,A,pa,eq,p,?_⟩
  intro D s η γ width pη pg pw M
  obtain ⟨d,big,ha,wall,sh,jump,ideal,all,launch,common,k⟩ := h η γ width pη pg pw M
  exact ⟨d,big,ha,wall,sh,jump,ideal,all,launch,k.apertures.fixed p _ (le_max_left ..),
    common,k,k.apertures⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

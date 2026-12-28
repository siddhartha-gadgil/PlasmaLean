/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniformLaw

/-! # One device for all nonnegative angular coefficients -/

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

theorem Conduction.Sections.uniform_price (ε : ℝ) {P : Parameters} {P₀ N Q U₀ : ℝ}
    (hq : P.q = 0.01) (hQ : P₀ ≤ Q) (hn : 0 ≤ N) (pu : 0 ≤ U₀) :
    ∃ X ≥ 0, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
        U₀ (Sheet.electricCost U₀ ConeGeometry.sheetConstant) X := by
  obtain ⟨X,px,h⟩ := uniform_work (chargeUnit ε) (by norm_num) le_rfl hq hQ hn U₀
    (Sheet.electricCost_nonneg pu ConeGeometry.sheetConstant_nonneg)
  exact ⟨X,px,fun α pos => h α pos _ rfl⟩

/-- Fix any two admissible launch zones. The pulse parameters, work allowance,
kinetic support radius and winding are then common to all nonnegative scattering
coefficients, including the collisionless angular law. -/
theorem ten_second_uniform_rates (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9),
    ∃ (P : Parameters) (P₀ N Q : ℝ), ∃ h : Preset x y P P₀ N Q,
    ∀ ε > (0:ℝ),
    ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ Q X ∧
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ ∃ ha : d.a = a,
      let x' : Zone d.a c 1 := ha.symm ▸ x
      let y' : Zone d.a c 0.9 := ha.symm ▸ y
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.UnifiedSurveys ε width η γ ∧
      Reacting x' y' pulsePermeability d.v d.H ∧ LaunchJumps x' y' ε d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → MeasuredRates d x' y' ε width η γ α P P₀ N Q X A h.radial := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,choose⟩ := priced_unified pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,?_⟩
  intro c x y
  obtain ⟨P,P₀,N,Q,h⟩ := preset x y
  refine ⟨P,P₀,N,Q,h,?_⟩
  intro ε he
  obtain ⟨X,px,work⟩ := Sections.uniform_price ε h.hq h.hQ h.hn pu
  let A := physical (chargeUnit ε) P₀ Q X
  refine ⟨X,px,A,?_,rfl,?_⟩
  · have hp := h.launch
    unfold A Stability.Peak.physical
    positivity
  intro η γ width pη pg pw M
  obtain ⟨V,q⟩ := large_protected pt κ pr he pη pg pw
  obtain ⟨d,big,ha,full,sh,jump,ideal,_,all⟩ := choose ε η γ width he pη pg pw (max M
    (max V (Sections.chargeThreshold ρ ε η (Sections.stripPrice κ ρ ε P N A))))
  obtain ⟨big,s⟩ := max_lt_iff.mp big
  obtain ⟨v,high⟩ := max_lt_iff.mp s
  obtain ⟨read,law⟩ := q d sh v
  subst a
  obtain ⟨r,_,g⟩ := d.trials x y
  exact ⟨d,big,rfl,full,sh,jump,ideal,all,r,(g ε he).1,
    fun α pos => h.recorded full jump read law he pη pos sh pr high (work α pos)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

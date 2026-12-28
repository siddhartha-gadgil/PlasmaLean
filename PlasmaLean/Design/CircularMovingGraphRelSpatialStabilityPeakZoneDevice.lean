/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZonePrice

/-! # One winding for every zone pair and every scattering law -/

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

/-- Geometry, kinetic budgets and winding precede the reaction parameter,
the two zone trajectories, and all six nonnegative scattering coefficients.
The same physical momentum support covers all these choices. -/
theorem ten_second_all_zones (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∃ C : ℝ, ∃ pc : 0 < C, ∃ P₀ > 0, ∃ N ≥ 0,
    ∀ ε > (0:ℝ), ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ P₀ X ∧
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.UnifiedSurveys ε width η γ ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y ε d.v d.H ∧
      ∃ h : Preset x y (commonParameters x.fit pc.le) P₀ N P₀,
      MeasuredBoxes d x y ε width η γ (commonParameters x.fit pc.le) P₀ N P₀ X A h.radial := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,choose⟩ := priced_unified pt pb
  obtain ⟨C,pc,P₀,N,pp,hn,common⟩ := zone_preset a
  refine ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,?_⟩
  intro ε he
  obtain ⟨X,px,work⟩ := zone_work (chargeUnit ε) (by norm_num) le_rfl pc.le
    (le_refl P₀) hn U₀ (Sheet.electricCost_nonneg pu ConeGeometry.sheetConstant_nonneg)
  let A := physical (chargeUnit ε) P₀ P₀ X
  let P := commonParameters (show (52000:ℝ) ∈ Icc (52000:ℝ) 52002 by constructor <;> norm_num)
    pc.le
  refine ⟨X,px,A,?_,rfl,?_⟩
  · unfold A Stability.Peak.physical
    positivity
  intro η γ width pη pg pw M
  obtain ⟨V,q⟩ := large_protected pt κ pr he pη pg pw
  obtain ⟨d,big,ha,full,sh,jump,ideal,_,all⟩ := choose ε η γ width he pη pg pw (max M
    (max V (Sections.chargeThreshold ρ ε η (Sections.stripPrice κ ρ ε P N A))))
  obtain ⟨big,s⟩ := max_lt_iff.mp big
  obtain ⟨v,high⟩ := max_lt_iff.mp s
  obtain ⟨read,law⟩ := q d sh v
  subst a
  refine ⟨d,big,rfl,full,sh,jump,ideal,all,?_⟩
  intro c x y
  obtain ⟨r,_,g⟩ := d.trials x y
  exact ⟨r,(g ε he).1,common x y,(common x y).boxes full jump read law he pη sh pr high
    (fun α pos => work x.fit α pos _ rfl)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

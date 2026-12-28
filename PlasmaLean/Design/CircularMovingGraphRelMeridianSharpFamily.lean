/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpPrepared

/-! # Reference family with a prescribed absolute charge budget -/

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


/-- The geometric bound is fixed before the magnetic unit, the tolerances
and the kinetic parameters. Both the finite-width current fraction and the
sharp charge budget can be made arbitrarily small by raising the amplitude. -/
theorem prescribed_family {τ b : ℝ} (pt : 0 < τ) (pb : 0 < b)
    (slabs : ∀ κ ρ, 0 < ρ → ∃ B > (0:ℝ), GlobalSlabs κ ρ B) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∀ w ∈ Ioc (0:ℝ) (SI.light*20),
      ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ ε η h ρ κ < d.l ∧
        Sections.chargeThreshold ρ ε γ B < d.l ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.NeutralTransport ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε η ∧
        Protected d ε w η γ ∧ Prescribed d ε w η γ ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧
          Sections.Currents d κ ρ ε Λ ∧ Sections.Typical d ε η Λ ∧
          d.MeasuredAt h ρ U ε η w Λ := by
  obtain ⟨a,K,ρ,h,U,pr,ph,pu,choose⟩ := Conduction.polar_family pt pb
  obtain ⟨B,pB,g⟩ := slabs K ρ pr
  refine ⟨a,K,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro ε η γ he pη pg w pw M
  obtain ⟨d,ea,big,large,full,sh,strength,ten,burn,n,sync,σ,pσ,get⟩ :=
    choose ε η he pη (max (max M (Sections.chargeThreshold ρ ε γ B))
      (max (threshold τ ε η ρ ρ K)
        (max (meridianThreshold K ρ ε η w) (meridianThreshold K ρ ε (η/18) SI.light))))
  obtain ⟨bnd,amp⟩ := max_lt_iff.mp big
  obtain ⟨big,e⟩ := max_lt_iff.mp bnd
  obtain ⟨s,more⟩ := max_lt_iff.mp amp
  obtain ⟨b,k⟩ := max_lt_iff.mp more
  have s₀ := PolarShape.sharp_sections d pr sh he pη k
  have f := PolarShape.centered d pr sh (lt_min ph pr) (min_le_right _ _) he pη pw.1 b
  have law := Sections.currents d sh pr he pη k
  have m : ∀ᶠ Λ in atTop, d.MeasuredAt h ρ U ε η w Λ := by
    filter_upwards [eventually_gt_atTop 0,get,sh.1.responses d pt pr he pη s,f,s₀] with Λ pl q r a tr
    exact ⟨q.2.2.1,q.2.2.2,r,a.fixed (lt_min ph pr) pl,a,tr⟩
  have protectedReadings : Protected d ε w η γ := g.protected sh pr pg e m law
  refine ⟨d,ea,big,large,e,full,sh,strength,ten,Device.NeutralRecords.transport (d:=d) (d.neutral_records full),
    burn,n,sync,protectedReadings,protectedReadings.prescribed he,σ,pσ,?_⟩
  filter_upwards [get,law,Sections.typical d sh pr he pη k,m] with Λ q l t j
  exact ⟨q.1,q.2.1,l,t,j⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

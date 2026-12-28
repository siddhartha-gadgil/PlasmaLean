/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveyCommon
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityControlled
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDevice

/-! # Simultaneous current measurements at fixed physical resolution -/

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

open Conduction


namespace Device

variable {τ b : ℝ}

/-- This clause concerns the separate class of perturbed neutral starts. -/
def NeutralTransport (d : Device τ b) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ θ ∈ Ioc (0:ℝ) η, Stability.Fits d.v θ ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.Controlled x y d.v d.H d.W ε θ d.sharp

theorem NeutralRecords.transport {d : Device τ b} (j : d.NeutralRecords) :
    d.NeutralTransport := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  intro η p
  obtain ⟨θ,l,f⟩ := Stability.fits_small m p
  exact ⟨θ,l,f,fun {_} x y ε he => (j x y ε he).controlled m d.sharp d.wall d.field_continuous f⟩

/-- The center and width range are specified before choosing a run.
The cuts also cross the protected disk of the meridional theorem. -/
structure MeasuredAt (d : Device τ b) (h ρ U ε η w Λ : ℝ) : Prop where
  relative : RelativeDesign d h ε η Λ
  population : PopulationAt d.v U Λ
  angular : AllResponses d ρ ε η Λ
  instrument : FixedWidth d w (min h ρ) ε η Λ
  centered : Centered d w (min h ρ) ε η Λ
  sharp : SharpSections d ε η Λ

end Device

/-- The physical half-width w, in metres, is chosen before field amplitude
and length scale. The forward meridian is fixed, and the same amplitude
works for absolute measurements at every meridian and signed charge transfers
on every prescribed offset in the central interval. -/
theorem fixed_width_family {τ b : ℝ} (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ w ∈ Ioc (0:ℝ) (SI.light*20),
      ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ ε η h ρ κ < d.l ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ Shape κ ρ d.v d.H ∧
        d.TenSeconds ∧ d.NeutralTransport ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε η ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧
          Sections.Currents d κ ρ ε Λ ∧ Sections.Typical d ε η Λ ∧
          d.MeasuredAt h ρ U ε η w Λ := by
  obtain ⟨a,K,ρ,h,U,pr,ph,pu,choose⟩ := Conduction.polar_family pt pb
  refine ⟨a,K,ρ,h,U,pr,ph,pu,?_⟩
  intro ε η he pη w pw M
  obtain ⟨d,ea,big,large,full,sh,_,ten,burn,n,sync,σ,pσ,get⟩ :=
    choose ε η he pη (max M (max (threshold τ ε η ρ ρ K)
      (max (meridianThreshold K ρ ε η w) (meridianThreshold K ρ ε (η/18) SI.light))))
  obtain ⟨big,amp⟩ := max_lt_iff.mp big
  obtain ⟨a,more⟩ := max_lt_iff.mp amp
  obtain ⟨b,k⟩ := max_lt_iff.mp more
  have s₀ := PolarShape.sharp_sections d pr sh he pη k
  have f := PolarShape.centered d pr sh (lt_min ph pr) (min_le_right _ _) he pη pw.1 b
  refine ⟨d,ea,big,large,full,sh.1,ten,Device.NeutralRecords.transport (d:=d) (d.neutral_records full),
    burn,n,sync,σ,pσ,?_⟩
  filter_upwards [eventually_gt_atTop 0,get,sh.1.responses d pt pr he pη a,f,s₀,Sections.currents d sh pr he pη k,
    Sections.typical d sh pr he pη k] with Λ pl q r s tr law samples
  exact ⟨q.1,q.2.1,law,samples,⟨q.2.2.1,q.2.2.2,r,s.fixed (lt_min ph pr) pl,s,tr⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

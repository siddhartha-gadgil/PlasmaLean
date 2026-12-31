/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPartition

/-! # A uniform quartic interval at a fixed launch for every rate and detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


/-- The lower clock is uniform over all six nonnegative rates, all
directions and all detectors containing the given rim. In particular
nothing is lost as one approaches a blind direction. -/
theorem all_detectors (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
    ∀ e : Space, ‖e‖ = 1 →
      Tritium.Fits (polarized r D e) (Sensor.price D e (coefficient r (α 0) (α 2)))
        η (c / Angular.six α) := by
  obtain ⟨ε,y,c,i,z⟩ := detector_transfer r₀ p q j
  obtain ⟨u,a,w⟩ := precise_common d y q
  refine ⟨min c u,⟨lt_min i.1 a,(min_le_left ..).trans i.2⟩,?_⟩
  intro α hα K r D g h e n
  rw [coefficient,baseline_unique r₀ r]
  exact z α hα r D g h e n _ a (w D g h)

/-- Simultaneous lower bounds on the measured quartic coefficients
and the interval on which total and polarized SI energies track them.
The launch, geometry, and observation rim are fixed before the rates. -/
theorem universal_clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      let U := coefficient r (α 0) (α 2)
      let T := c/Angular.six α
      m*(1+α 0+α 2)^2 ≤ totalPrice U ∧
      Tritium.Fits (totalJoules r) (totalPrice U) η T ∧
      ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 →
      m ≤ Sensor.price D e U ∧
      Tritium.Fits (polarized r D e) (Sensor.price D e U) η T := by
  obtain ⟨a,g,m,w,k⟩ := clock r₀ p (le_refl 0) q j
  obtain ⟨c,v,t⟩ := all_detectors r₀ p q j
  refine ⟨min a c,⟨lt_min g.1 v.1,(min_le_left ..).trans g.2⟩,m,w,?_⟩
  intro α l K r U T
  have u := zero_le_one.trans (six_one l)
  obtain ⟨i,h,y⟩ := k α l r
  refine ⟨i,fun z b => h z (Ioc_subset_Ioc_right
    (div_le_div_of_nonneg_right (min_le_left ..) u) b),?_⟩
  intro D b f e n
  exact ⟨(y D b f e n).1,fun z a => t α l r D b f e n z
    (Ioc_subset_Ioc_right (div_le_div_of_nonneg_right (min_le_right ..) u) a)⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

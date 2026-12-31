/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFourDetector

/-! # A sharp lower clock excluding thermal helium and neutrons -/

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

/-- A common exposure threshold before every physical realization,
every choice of six nonnegative rates, all measurable windows containing
one fixed rim and all polarization directions. The interval length is
independent of the neutron and thermal-helium rates. -/
theorem four_clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      let U := coefficient r (α 0) (α 2)
      let T := c/four α
      m*(1+α 0+α 2)^2 ≤ totalPrice U ∧
      Tritium.Fits (totalJoules r) (totalPrice U) η T ∧
      ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 →
      m ≤ Sensor.price D e U ∧
      Tritium.Fits (polarized r D e) (Sensor.price D e U) η T := by
  obtain ⟨m,im,u⟩ := total_floor r₀ p
  obtain ⟨n,jn,v⟩ := common_floor r₀ p q
  obtain ⟨ε,pε,z⟩ := relative_transfer im j.1 j.2
  obtain ⟨a,g,b⟩ := signature_four r₀ p pε
  obtain ⟨ε',u',c,i,h⟩ := detector_four r₀ p q j
  obtain ⟨o,j₀,w⟩ := precise_common d u' q
  refine ⟨min a (min c o),⟨lt_min g.1 (lt_min i.1 j₀),(min_le_left ..).trans g.2⟩,
    min m n,lt_min im jn,?_⟩
  intro α l K r U T
  have y := zero_le_one.trans (four_one l)
  have x := u r _ (l 0) _ (l 2)
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans x,?_,?_⟩
  · intro t ht
    obtain ⟨k,p₁⟩ := b α l r t (Ioc_subset_Ioc_right
      (div_le_div_of_nonneg_right (min_le_left ..) y) ht)
    have j : 0 < 1+α 0+α 2 := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (l 0)) (l 2)
    refine z _ j ‖signature r t‖ ‖U‖ _ _ t (norm_nonneg _) (norm_nonneg _) ht.1 ?_ rfl x
      ((abs_norm_sub_norm_le ..).trans p₁)
    rw [(normalized_energy _ 0 r MeasurableSet.univ k).2,totalPrice]
    ring
  intro D b f e n
  refine ⟨(min_le_right ..).trans (v r D f e n _ (l 0) _ (l 2)),?_⟩
  unfold U
  rw [coefficient,baseline_unique r₀ r]
  exact fun t i => h α l r D b f e n o j₀ (w D b f) t
    (Ioc_subset_Ioc_right (div_le_div_of_nonneg_right (min_le_right ..) y) i)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

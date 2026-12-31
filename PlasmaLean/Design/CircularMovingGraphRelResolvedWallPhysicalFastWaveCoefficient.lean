/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveFieldSlope
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialElectric

/-! # The electric quadratic coefficient, including vanishing scattering -/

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

theorem electric_scatter (d : Loaded b W S w Λ) (i : Fin 6) :
    Onset.project (scatter d.profile.data i) = scatter d.profile.data i := by
  apply Lp.ext
  filter_upwards [Onset.select.coeFn_compLpL (scatter d.profile.data i),
    scatter_ae d.profile.data i] with z j k
  rw [Onset.project,j,k]
  unfold dipoleSlope
  apply Onset.Exposure.fixed_integral
  intro p
  rw [map_smul,Species.weight,map_smul,select_electric]

/-- Coefficient of t² in the electromagnetic state. The sign corresponds to
Ampère's current source in the physical Duhamel equation. -/
def jet (r : Physical d L hi α K) (s t : ℝ) :=
  (-2:ℝ)⁻¹ • coefficient r s t

theorem intrinsic (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) :
    jet r = jet r₀ := by
  funext s t
  rw [jet,coefficient,baseline_unique r₀ r]
  rfl

theorem jet_zero (r₀ : Physical d L hi a K₀) :
    jet r₀ 0 0 = (-2:ℝ)⁻¹ • baseline r₀ := by
  simp [jet,coefficient]

theorem jet_electric (r₀ : Physical d L hi a K₀) (s t : ℝ) :
    Onset.project (jet r₀ s t) = jet r₀ s t := by
  rw [jet,coefficient,map_smul,map_add,map_add,map_smul,map_smul,
    electric_scatter,electric_scatter,baseline,project_current _ _ (driver_mem _)]

theorem no_magnetic (r₀ : Physical d L hi a K₀) (s t : ℝ) :
    ∀ᵐ z, readB (jet r₀ s t z) = 0 := by
  have h := Onset.select.coeFn_compLpL (jet r₀ s t)
  rw [show Onset.select.compLpL 2 volume (jet r₀ s t) = _ from jet_electric r₀ s t] at h
  filter_upwards [h] with z j
  rw [show jet r₀ s t z = Onset.select (jet r₀ s t z) from j,Onset.select,
    ContinuousLinearMap.comp_apply]
  ext x
  fin_cases x <;> simp [readB,injection]

def jetError (r : Physical d L hi α K) (t : ℝ) :=
  (t^2)⁻¹ • (actual r t - field v d.width d.length) - jet r (α 0) (α 2)

theorem approximation (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (j : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ t > (0:ℝ), Angular.six α * t ≤ c →
      ‖jetError r t‖ ≤ η * (1+α 0+α 2) := by
  obtain ⟨c,i,h⟩ := field_six r₀ m (show 0 < 2 * η by positivity)
  refine ⟨c,i,?_⟩
  intro α hp K r t p q
  have u := h α hp r t p q
  rw [jetError,intrinsic r₀ r,jet,← show
    (-2:ℝ)⁻¹ • normalizedChange r t = (t^2)⁻¹ • (actual r t - field v d.width d.length)
      from inv_smul_smul₀ (by norm_num : (-2:ℝ) ≠ 0) _,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans_eq (by norm_num; ring)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

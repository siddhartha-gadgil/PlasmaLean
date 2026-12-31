/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronPairTotal

/-! # Uniform half-diameter estimate for first-exit measurements -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem half (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10, ∀ A : Set Space,
      MeasurableSet A → volume A ≠ ⊤ → Convex ℝ A →
      ∀ D ≥ (0:ℝ), (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) →
      ∀ q : Space → ℝ, Continuous q → (∀ p ∈ band, 0 ≤ q p) → (∀ p, q (-p) = q p) →
      emitted r A q (max 0 (t-3.227*D)) ≤ 2*exit r A q t +
        Real.sqrt (volume.real A * ∫ p in band, q p ^2) * (B*η) := by
  obtain ⟨V,j,H,p,C,w,g⟩ := c₀.source_rate h f y
  refine ⟨H,p,10.5*C,by positivity,?_⟩
  intro η e α n _ k K r t u A a v₀ c D d₀ b₀ q l o q₁
  obtain ⟨Z,src,i,_⟩ := g η e α n k r
  have m := (screen_mem a v₀ (l.measurable.indicator band_meas) (band_mem l)).coeFn_toLp
  have z (p : Space) : band.indicator q (reverse p) = band.indicator q p := by
    change band.indicator q (-p) = _
    simp [indicator,band,q₁]
  have r₀ (p : Space) : 0 ≤ band.indicator q p := by
    by_cases x : p ∈ band
    · rw [indicator_of_mem x]
      exact o _ x
    rw [indicator_of_notMem x]
  have v := pair_total r src a m z r₀ d₀ b₀ y j u i w.le e
  have s : (∫ v, (band.indicator q v)^2) = ∫ v in band, q v ^2 := by
    rw [← integral_indicator band_meas]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : v ∈ band <;> simp [h]
  rw [emitted_band,actual_band] at v
  rw [exit_eq r c,← s,← screen_norm a m,Real.sqrt_sq (norm_nonneg _)]
  exact v

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

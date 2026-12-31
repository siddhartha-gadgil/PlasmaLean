/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronCount

/-! # First-exit count and energy from an arbitrary finite convex region -/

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

variable {C : ℝ}

theorem tested (r : Physical d L hi α K)
    (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (k : Charged.Tracking Z V C η) (c : 0 ≤ C) (e : η ∈ Ioc (0:ℝ) 1)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (f : Charged.RadialHistory b Y V)
    (p : t ∈ Icc (0:ℝ) 10) (a : MeasurableSet A) (l : volume A ≠ ⊤) (j : Continuous q) :
    actual r A q true t - actual r A q false t = emitted r A q t - inventory r A q t ∧
    ∀ o, |actual r A q o t - tally A q o t V| ≤
      Real.sqrt (volume.real A * ∫ v in band, q v ^2) * (10.5*C*η) := by
  obtain ⟨b,g⟩ := flux r n m src k c e p a l (j.measurable.indicator band_meas) (band_mem j)
  rw [actual_band,actual_band,emitted_band,inventory_band r n m src p (k.prefix c e p).1] at b
  refine ⟨b,fun o => ?_⟩
  have w := g o
  have z : (∫ v, (band.indicator q v)^2) = ∫ v in band, q v ^2 := by
    rw [← integral_indicator band_meas]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : v ∈ band <;> simp [h]
  rwa [z,actual_band,tally_band h y f p] at w

theorem nonneg (r : Physical d L hi α K) (j : ∀ p ∈ band, 0 ≤ q p)
    (A : Set Space) (t : ℝ) (o : Bool) :
    0 ≤ actual r A q o t := by
  apply integral_nonneg
  intro s
  apply integral_nonneg
  intro z
  apply integral_nonneg_of_ae
  filter_upwards [slot r s z] with p h
  by_cases a : p ∈ band
  · exact mul_nonneg h.1 (by split; exact j p a; exact le_rfl)
  rw [h.2 a,zero_mul]
  exact le_rfl

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

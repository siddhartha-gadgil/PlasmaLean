/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLag

/-! # Actual zero-scattering neutron law at every charged rate -/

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

/-- No lower bound on any charged scattering rate is needed. In kinetic
coordinates 6.454 times the receiving diameter is a flight time in seconds.
The second term in the exchange counts outside-born neutrons retained at t. -/
theorem release (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (f : L ≤ F) (p : t ∈ Icc (0:ℝ) 10)
    (a : MeasurableSet A) (v : volume A ≠ ⊤) (c : Convex ℝ A)
    (j : Continuous q) (u : ∀ p ∈ band, 0 ≤ q p)
    {D : ℝ} (d₀ : 0 ≤ D) (b : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    exit r A q t ∈ Icc (emitted r A q (t-6.454*D)) (emitted r A q t) ∧
    exit r A q t - actual r A q false t = emitted r A q t - inventory r A q t := by
  refine ⟨release_formula r n f p a v c j u d₀ b,?_⟩
  obtain ⟨Z,g,src⟩ := source_finite r n f
  have i := g.mono_set (Ioc_subset_Ioc_right p.2)
  have e := screen_mem a v (j.measurable.indicator band_meas) (band_mem j)
  have h := physical_balance r a e.coeFn_toLp n m p src i
  rw [actual_band,actual_band,emitted_band,inventory_band r n m src p i] at h
  rw [exit_eq r c]
  exact h

theorem event_release (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (f : L ≤ F) (p : t ∈ Icc (0:ℝ) 10)
    (a : MeasurableSet A) (v₀ : volume A ≠ ⊤) (c : Convex ℝ A)
    {D : ℝ} (d₀ : 0 ≤ D) (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    let fired := fun t : ℝ =>
      ∫ s in Ioc (0:ℝ) t, ∫ z in A, Operation.events v.a.p b.P (r.cells s z)
    exit r A (fun _ => 1) t ∈ Icc (fired (t-6.454*D)) (fired t) ∧
    exit r A (fun _ => 1) t - actual r A (fun _ => 1) false t =
      fired t - inventory r A (fun _ => 1) t := by
  have g := release r n m f p a v₀ c (q:=fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) d₀ b₀
  rw [count_source,count_source] at g
  exact g

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

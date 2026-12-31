/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronPrompt

/-! # Balanced energy in ballistic first exits -/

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

def power (r : Physical d L hi α K) (A : Set Space) (s : ℝ) :=
  ∫ z in A, Q * Operation.events v.a.p b.P (r.cells s z) +
    Operation.lossK v.a.p b.P (r.cells s z) - Operation.produced v.a.p b.P (r.cells s z)

theorem energy_source (r : Physical d L hi α K) (A : Set Space) (t : ℝ) :
    emitted r A (Kernel.kineticTest Collision.N) t =
      ∫ s in Ioc (0:ℝ) t, power r A s := by
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with z
  have h : Packed b.P (b.P.A+10*b.N) L (r.cells s z) :=
    ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  exact Operation.neutron_kinetic v.a.p h

theorem energy_release (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (f : L ≤ F) (p : t ∈ Icc (0:ℝ) 10)
    (a : MeasurableSet A) (v₀ : volume A ≠ ⊤) (c : Convex ℝ A)
    {D : ℝ} (d₀ : 0 ≤ D) (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    let heat := fun t : ℝ => ∫ s in Ioc (0:ℝ) t, power r A s
    let q := Kernel.kineticTest Collision.N
    exit r A q t ∈ Icc (heat (t-6.454*D)) (heat t) ∧
    exit r A q t - actual r A q false t = heat t - inventory r A q t := by
  have j : Continuous (Kernel.kineticTest Collision.N) :=
    (shellK_smooth Collision.positive.2.2.2).continuous
  have u (p : Space) (_ : p ∈ band) : 0 ≤ Kernel.kineticTest Collision.N p := by
    change 0 ≤ Real.sqrt (Collision.N^2 + ‖p‖^2) - Collision.N
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have g := release r n m f p a v₀ c j u d₀ b₀
  rw [energy_source,energy_source] at g
  exact g

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

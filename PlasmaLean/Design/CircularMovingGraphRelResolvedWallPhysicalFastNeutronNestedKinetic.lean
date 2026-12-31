/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedEnergy

/-! # Prefix bounds on escaped kinetic energy -/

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

theorem kinetic_ratio (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (f : L ≤ F)
    (p : t ∈ Icc (0:ℝ) 10) (a : MeasurableSet A) (v₀ : volume A ≠ ⊤)
    (o : Bool) :
    actual r A (Kernel.kineticTest Collision.N) o t ∈
      Icc (11489 * actual r A (fun _ => 1) o t) (16290 * actual r A (fun _ => 1) o t) := by
  obtain ⟨Z,j,src⟩ := source_finite r n f
  have i := j.mono_set (Ioc_subset_Ioc_right p.2)
  have x : Continuous (fun _ : Space => (1:ℝ)) := continuous_const
  have y : Continuous (Kernel.kineticTest Collision.N) :=
    (shellK_smooth Collision.positive.2.2.2).continuous
  have m := (screen_mem a v₀ (x.measurable.indicator band_meas) (band_mem x)).coeFn_toLp
  have k := (screen_mem a v₀ (y.measurable.indicator band_meas) (band_mem y)).coeFn_toLp
  have j₁ := count_actual r a m o p src
  have j₂ := count_actual r a k o p src
  rw [actual_band] at j₁ j₂
  rw [← j₁,← j₂,count,count,← integral_const_mul,← integral_const_mul]
  have g := count_int (gate_cont a _ o t) (gate_norm a m o t) i
  have h := count_int (gate_cont a _ o t) (gate_norm a k o t) i
  have w := (ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Ioc (0:ℝ) t) measurableSet_Ioc).mono
    (fun s u => in_shell r (src s ⟨u.1.le,u.2.trans p.2⟩) a m k o t)
  exact ⟨integral_mono_ae (g.const_mul _) h (w.mono fun _ g => g.1),
    integral_mono_ae h (g.const_mul _) (w.mono fun _ g => g.2)⟩

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

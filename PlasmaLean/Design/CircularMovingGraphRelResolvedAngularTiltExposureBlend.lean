/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureAdd

/-! # Smooth interpolation of local source corrections -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

def Flexible (X : ℝ → Species.Phase → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Reachable (fun s z => g s * X s z)

theorem flexible_zero : Flexible (0 : ℝ → Species.Phase → ℝ) := by
  intro g _
  convert reachable_zero using 1
  funext t z
  simp

theorem Flexible.reachable (h : Flexible X) : Reachable X := by
  simpa only [one_mul] using h (fun _ => 1) contDiff_const

def blend (g : ℝ → ℝ) (X Y : ℝ → Species.Phase → ℝ) (s : ℝ) :=
  g s • X s + (1-g s) • Y s

theorem Flexible.blend (h : Flexible X) (k : Flexible Y)
    {g : ℝ → ℝ} (v : ContDiff ℝ ∞ g) : Flexible (Exposure.blend g X Y) := by
  intro a b
  have i := (h _ (b.mul v)).add (k _ (b.mul (contDiff_const (c:=(1:ℝ)) |>.sub v)))
  convert i using 1
  funext t z
  simp only [Pi.add_apply,Exposure.blend,Pi.smul_apply,
    smul_eq_mul,mul_add,mul_assoc]

theorem blend_bound {x y z : Species.Phase → ℝ} {η g : ℝ} (a : 0 ≤ g) (b : g ≤ 1)
    (h : Angular.Bound (z-x) η) (k : Angular.Bound (z-y) η) :
    Angular.Bound (z - (g • x + (1-g) • y)) η := by
  have c := (h.smul g).add (k.smul (1-g))
  rw [abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b),← add_mul,
    add_sub_cancel,one_mul] at c
  convert c using 1
  module


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

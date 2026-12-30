/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDescend

/-! # Multiplication by time cutoffs and blending of packet trials -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

def Flexible (X : ℝ → Species.Phase → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → a.Attain (fun s z => g s * X s z)

theorem flexible_zero : a.Flexible 0 := by
  intro g _
  convert a.attain_zero using 1
  funext t z
  simp

theorem packet_flexible {G : Species.Phase → ℝ} (h : Packets G) :
    a.Flexible (fun _ => G) := by
  refine h (fun f => a.Flexible (fun _ => f)) a.flexible_zero ?_ ?_
  · intro A B u v g c
    convert (u g c).add (v g c) using 1
    funext t z
    simp only [Pi.add_apply,mul_add]
  intro A u b n g c
  have j : Radial (fun t z => A z * g t) := by
    refine ⟨u.toProfile.mul (Y:=fun t _ => g t) (fun _ => c.comp contDiff_fst),?_⟩
    intro t x i p p' e
    exact congrArg (· * g t) (u.constant 0 x i p p' e)
  convert a.attainable_packet j b n using 1
  funext s z
  simp only [packet]
  ring

variable {a}

theorem Flexible.blend (h : a.Flexible X) (k : a.Flexible Y)
    {g : ℝ → ℝ} (v : ContDiff ℝ ∞ g) : a.Flexible (Exposure.blend g X Y) := by
  intro q b
  have i := (h _ (b.mul v)).add (k _ (b.mul (contDiff_const (c:=(1:ℝ)) |>.sub v)))
  convert i using 1
  funext t z
  simp only [Pi.add_apply,Exposure.blend,Pi.smul_apply,
    smul_eq_mul,mul_add,mul_assoc]

theorem Flexible.attain (h : a.Flexible X) : a.Attain X := by
  simpa only [one_mul] using h (fun _ => 1) contDiff_const

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

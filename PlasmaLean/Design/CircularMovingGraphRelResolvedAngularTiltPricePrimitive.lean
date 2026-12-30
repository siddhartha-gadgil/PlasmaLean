/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSupport

/-! # Magnetic periods and single-valued primitives on outer supporting caps -/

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


namespace Sensor
open Real Forms Contract

/-- The two period arguments are full increments, in meridional
and toroidal order. Only tangential data enter. -/
structure Lifted (v : Device τ β) (X : Space → Space) (U : Plane → ℝ) (m a : ℝ) : Prop where
  first : ∀ x y, U (x+2*π,y) = U (x,y) + m
  second : ∀ x y, U (x,y+2*π) = U (x,y) + a
  diff : Differentiable ℝ U
  slope : ∀ q u, fderiv ℝ U q u = ⟪X (chart v q),fderiv ℝ (chart v) q u⟫

variable {U V : Plane → ℝ} {m n a b : ℝ} {Θ : ℝ → ℝ → ℝ}

/-- Remove the longitudinal period by adding a multiple of the jump
primitive, then unwind the meridional period on the supporting cap.
Neither operation changes the derivative in the sheet direction. -/
theorem Lifted.cap {e : Space} (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (f : Lifted v (exterior v) U m a) (g : Lifted v (discontinuity v) V n b)
    (k : b ≠ 0) (u : ‖e‖ = 1) : CapPotential v e := by
  obtain ⟨c,σ,l,i⟩ := cap_cut u p
  let W := fun q => U q - a / b * V q - (m - a / b * n) * branch Θ σ q
  refine ⟨c,l,W,?_,?_⟩
  · constructor
    · intro x y
      unfold W
      rw [f.first,g.first,(branch_increment p σ x y).1]
      ring
    intro x y
    unfold W
    rw [f.second,g.second,(branch_increment p σ x y).2]
    field_simp
    ring
  intro q r
  have t : W =ᶠ[𝓝 q] fun z => U z - a / b * V z - (m - a / b * n) * branch Θ σ q := by
    filter_upwards [branch_local p.continuous (i q r)] with z h
    unfold W
    rw [h]
  have d := (((f.diff q).hasFDerivAt.sub ((g.diff q).hasFDerivAt.const_mul (a/b))).sub_const
    ((m - a / b * n) * branch Θ σ q)).congr_of_eventuallyEq t
  refine ⟨d.differentiableAt,?_⟩
  intro z h
  rw [d.fderiv]
  simp [f.slope,g.slope,h,sheet_gap]

theorem Lifted.span (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (f : Lifted v (exterior v) U m a) (g : Lifted v (discontinuity v) V n b)
    (k : b ≠ 0) (h : Oblique v) : SharpSpan v :=
  h.span fun _ => f.cap p g k

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

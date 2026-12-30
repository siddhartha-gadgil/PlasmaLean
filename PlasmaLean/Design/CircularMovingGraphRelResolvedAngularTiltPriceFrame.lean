/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePrimitive

/-! # Active angular directions from magnetic periods and the outer flux frame -/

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

/-- The pointwise nonparallelism required by the cap argument already
follows from the frame of magnetic fluxes used in the coil construction. -/
theorem oblique_of_frame (h : FluxFrame (chart v) (v.v.G ∘ chart v) (exterior v ∘ chart v)) :
    Oblique v := by
  obtain ⟨U,V,f,i,j⟩ := h
  intro q l
  obtain ⟨u,a⟩ := sheet_tangent v q
  obtain ⟨r,s,_,_,_,_,b⟩ := f.inv u
  have w := sheet_gap v q
  change ⟪exterior v (chart v q) - v.v.G (chart v q),sheet v q⟫ = 0 at w
  rw [inner_sub_left,l,zero_sub,neg_eq_zero] at w
  have k := real_inner_self_pos.mpr (sheet_nonzero v q)
  rw [← b q,map_add,map_smul,map_smul,i,j] at a
  have c := congrArg (fun z => ⟪z,sheet v q⟫) a
  simp only [Function.comp_apply,inner_add_left,real_inner_smul_left,w,l,mul_zero,add_zero] at c
  exact k.ne c

variable {U V : Plane → ℝ} {m n a b : ℝ} {Θ : ℝ → ℝ → ℝ}

theorem Lifted.jump (f : Lifted v (exterior v) U m a) (g : Lifted v v.v.G V n b) :
    Lifted v (discontinuity v) (U - V) (m-n) (a-b) := by
  refine ⟨?_,?_,f.diff.sub g.diff,?_⟩
  · intro x y
    simp only [Pi.sub_apply,f.first,g.first]
    ring
  · intro x y
    simp only [Pi.sub_apply,f.second,g.second]
    ring
  intro q z
  rw [fderiv_sub (f.diff q) (g.diff q),sub_apply,f.slope,g.slope,← inner_sub_left]
  rfl

/-- A nonzero toroidal period of the field difference suffices.
The two meridional periods may be arbitrary. -/
theorem frame_span (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (f : Lifted v (exterior v) U m a) (g : Lifted v v.v.G V n b) (k : a ≠ b)
    (h : FluxFrame (chart v) (v.v.G ∘ chart v) (exterior v ∘ chart v)) : SharpSpan v :=
  f.span p (f.jump g) (sub_ne_zero.mpr k) (oblique_of_frame h)

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

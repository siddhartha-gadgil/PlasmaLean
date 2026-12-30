/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationHorizons

/-! # Strict convexity of the secant for one radial momentum -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem lost_derivative {r : ℝ} (p : 0 < s) (z : ℝ) :
    HasDerivAt (fun x : ℝ => s⁻¹ * lost (s*x) r)
      ((2/r^3) * Real.exp (-(2/r^3)*(s*z))) z := by
  have h := (((hasDerivAt_id' z).const_mul s).const_mul (-(2/r^3))).exp
  convert (h.const_sub 1).const_mul s⁻¹ using 1
  · rfl
  field_simp

theorem lost_convex {r z u v : ℝ} (b : 0 < z) (m : 0 < r)
    (p : 0 < s) (q : 0 < t) (n : s ≠ t) (i : 0 < u) (j : 0 < v) (w : u+v = 1) :
    (u*s+v*t)⁻¹ * lost ((u*s+v*t)*z) r <
      u*(s⁻¹*lost (s*z) r) + v*(t⁻¹*lost (t*z) r) := by
  let f (s z : ℝ) := s⁻¹*lost (s*z) r
  let g (z : ℝ) := u*f s z + v*f t z - f (u*s+v*t) z
  have h : 0 < u*s+v*t := by positivity
  have a : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · unfold g f lost
      fun_prop
    intro x hx
    rw [interior_Ici] at hx
    have l : 0 < x := hx
    have e : -(2/r^3)*(s*x) ≠ -(2/r^3)*(t*x) := by
      intro c
      exact n (mul_right_cancel₀ l.ne' (mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) c))

    have k := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) e i j w
    simp only [smul_eq_mul] at k
    rw [show u * (-(2/r^3)*(s*x)) + v * (-(2/r^3)*(t*x)) =
      -(2/r^3)*((u*s+v*t)*x) by ring] at k
    have d := (((lost_derivative (r:=r) p x).const_mul u).add
      ((lost_derivative (r:=r) q x).const_mul v)).sub (lost_derivative (r:=r) h x)
    refine lt_of_lt_of_eq ?_ d.deriv.symm
    linarith only [mul_lt_mul_of_pos_left k (by positivity : 0 < 2/r^3)]
  have k : g 0 < g z := a le_rfl b.le b
  rw [show g 0 = 0 by simp [g,f,lost] ] at k
  exact sub_pos.mp k

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

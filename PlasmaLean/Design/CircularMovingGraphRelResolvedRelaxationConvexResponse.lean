/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationConvexLoss

/-! # The angular current of a convexity difference -/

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

variable {u₁ u₂ z : ℝ}

def chord (s t u v z r : ℝ) :=
  u*(s⁻¹*lost (s*z) r) + v*(t⁻¹*lost (t*z) r) - (u*s+v*t)⁻¹ * lost ((u*s+v*t)*z) r

theorem chord_eq (Z : Zone a c 1) (q : ℝ) (Y : Data) (i : Fin 6) (s t u v z : ℝ) :
    radial Z q Y i (chord s t u v z) =
      (u*s⁻¹) • radial Z q Y i (lost (s*z)) + (v*t⁻¹) • radial Z q Y i (lost (t*z)) -
      (u*s+v*t)⁻¹ • radial Z q Y i (lost ((u*s+v*t)*z)) := by
  funext p
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,radial,chord,smul_eq_mul]
  ring

theorem current_chord (i : Fin 6) (k : 0 < z)
    (p : 0 < s) (q₀ : 0 < t) (m : 0 < u₁) (n : 0 < u₂) :
    MemLp (radial Z q Y i (chord s t u₁ u₂ z)) 2 Species.ν ∧
    toCurrent q R (radial Z q Y i (chord s t u₁ u₂ z)) =
     u₁ • (s⁻¹ • response l i (s*z)) + u₂ • (t⁻¹ • response l i (t*z)) -
       (u₁*s+u₂*t)⁻¹ • response l i ((u₁*s+u₂*t)*z) := by
  have a := lost_mem l i (mul_pos p k).le
  have b := lost_mem l i (mul_pos q₀ k).le
  have c := lost_mem l i (mul_pos (add_pos (mul_pos m p) (mul_pos n q₀)) k).le

  have aux {f g : Species.Phase → ℝ}
      (f₀ : MemLp f 2 Species.ν) (g₀ : MemLp g 2 Species.ν) :
      toCurrent q R (f+g) = toCurrent q R f + toCurrent q R g := by
    simpa only [add_sub_cancel_left] using subtract q R (f₀.add g₀) f₀
  have A := a.const_smul (u₁*s⁻¹)
  have B := b.const_smul (u₂*t⁻¹)
  have C := c.const_smul ((u₁*s+u₂*t)⁻¹)
  rw [chord_eq]
  refine ⟨(A.add B).sub C,?_⟩
  rw [response,response,response,smul_smul,smul_smul,
    ← current_scale a,← current_scale b,← current_scale c,
    ← aux A B,subtract _ _ (A.add B) C,add_sub_cancel_left]

theorem response_convex (d : BalancedPulse b W S w Λ L F hi rate) (r : i = 0 ∨ i = 2)
    (k : 0 < z) (p : 0 < s) (q : 0 < t) (e : s ≠ t) (m : 0 < u₁) (n : 0 < u₂)
    (w : u₁+u₂ = 1) :
    Forward (current₀ d)
      (u₁ • (s⁻¹ • response d.profile.data i (s*z)) +
        u₂ • (t⁻¹ • response d.profile.data i (t*z)) -
        (u₁*s+u₂*t)⁻¹ • response d.profile.data i ((u₁*s+u₂*t)*z)) := by
  obtain ⟨h,b⟩ := current_chord d.profile.data i k p q m n
  rw [← b]
  exact radial_forward d r (fun _ a => sub_pos.mpr (lost_convex k a p q e m n w)) h

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

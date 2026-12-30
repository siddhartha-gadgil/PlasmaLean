/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationConvexResponse

/-! # The limiting secants bend toward the launch current -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {u₁ u₂ : ℝ}

theorem average_convex (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2)
    (k : 0 < z) (p : 0 < s) (q : 0 < t) (e : s ≠ t) (m : 0 < u₁) (n : 0 < u₂)
    (w : u₁+u₂ = 1) :
    Bright (current₀ d) P
      (u₁ • (s⁻¹ • average d.profile.data i (s*z)) +
        u₂ • (t⁻¹ • average d.profile.data i (t*z)) -
        (u₁*s+u₂*t)⁻¹ • average d.profile.data i ((u₁*s+u₂*t)*z)) := by
  have a : IntervalIntegrable (fun y => u₁ • s⁻¹ • response d.profile.data i (s*z*y))
      volume 0 1 :=
    ((interval d.profile.data i (mul_pos p k).le zero_le_one).smul s⁻¹).smul u₁
  have b : IntervalIntegrable (fun y => u₂ • t⁻¹ • response d.profile.data i (t*z*y))
      volume 0 1 :=
    ((interval d.profile.data i (mul_pos q k).le zero_le_one).smul t⁻¹).smul u₂
  have c : IntervalIntegrable (fun y => (u₁*s+u₂*t)⁻¹ • response d.profile.data i ((u₁*s+u₂*t)*z*y))
      volume 0 1 :=
    (interval d.profile.data i (mul_pos (add_pos
      (mul_pos m p) (mul_pos n q)) k).le zero_le_one).smul ((u₁*s+u₂*t)⁻¹)
  simp only [average,← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_add a b,← intervalIntegral.integral_sub (a.add b) c]
  apply bright_average ((a.add b).sub c)
  intro y v
  simp only [mul_assoc]
  exact h.bright (response_convex d r (mul_pos k v.1) p q e m n w)

theorem secant_convex (h : Visible (current₀ d) P) (a : 0 ≤ x₁) (b : 0 ≤ x₂)
    (k : 0 < x₁+x₂) (p : 0 < s) (q : 0 < t) (e : s ≠ t)
    (m : 0 < u₁) (n : 0 < u₂) (w : u₁+u₂ = 1) :
    Bright (current₀ d) P
      (u₁ • secant d.profile.data x₁ x₂ s +
        u₂ • secant d.profile.data x₁ x₂ t -
        secant d.profile.data x₁ x₂ (u₁*s+u₂*t)) := by
  simp only [secant,profile,smul_add]
  rw [add_add_add_comm,add_sub_add_comm]
  rcases a.eq_or_lt with v|v
  · rw [← v]
    simp only [mul_zero,average_zero,smul_zero,zero_add,sub_zero]
    exact average_convex d h (.inr rfl) (show 0 < x₂ by linarith) p q e m n w
  apply (average_convex d h (.inl rfl) v p q e m n w).add h
  rcases b.eq_or_lt with u|u
  · rw [← u]
    simp only [mul_zero,average_zero,smul_zero,zero_add,sub_zero]
    exact along_zero _
  exact (average_convex d h (.inr rfl) u p q e m n w).1

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

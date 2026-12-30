/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationMixed

/-! # Secants along arbitrary nonnegative exposure rays -/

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

/-- The derivative at zero on the exposure ray through `(x,y)`. -/
def slope (i : Fin 6) := (2:ℝ)⁻¹ • (-scatter l i)

def tangent (x y : ℝ) := x • slope l 0 + y • slope l 2

/-- The secant field on that ray, before the observation. -/
def secant (x y t : ℝ) := t⁻¹ • profile l (t*x) (t*y)

variable {x₁ x₂ : ℝ}

theorem average_ray_zero (i : Fin 6) (p : 0 ≤ x₁) :
    Tendsto (fun t : ℝ => t⁻¹ • average l i (t*x₁)) (𝓝[>] 0) (𝓝 (x₁ • slope l i)) := by
  rcases p.eq_or_lt with e|e
  · simp only [← e,mul_zero,average_zero,smul_zero,zero_smul]
    exact tendsto_const_nhds
  have h : Tendsto (fun t : ℝ => t*x₁) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const x₁),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t a
    exact mul_pos a e
  apply (((small_slope l i).comp h).const_smul x₁).congr'
  filter_upwards with t
  simp only [Function.comp_apply,smul_smul,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ e.ne',one_mul]

theorem secant_zero (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    Tendsto (secant l x₁ x₂) (𝓝[>] 0) (𝓝 (tangent l x₁ x₂)) := by
  unfold secant profile tangent
  simp only [smul_add]
  exact
    (average_ray_zero l 0 p).add (average_ray_zero l 2 q)

theorem ray_cont (i : Fin 6) (p : 0 ≤ x₁) :
    ContinuousOn (fun t => average l i (t*x₁)) (Ioi 0) :=
  (average_cont l i).comp (continuous_id'.mul continuous_const).continuousOn
    (fun _ h => mul_nonneg (le_of_lt h) p)

theorem secant_cont (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    ContinuousOn (secant l x₁ x₂) (Ioi 0) :=
  ((continuous_id'.continuousOn (s:=Ioi (0:ℝ))).inv₀ fun _ h => ne_of_gt h).smul
    ((ray_cont l 0 p).add (ray_cont l 2 q))

theorem secant_top (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    Tendsto (secant l x₁ x₂) atTop (𝓝 0) := by
  have aux (i : Fin 6) (x : ℝ) (a : 0 ≤ x) :
      ∃ V, Tendsto (fun t => average l i (t*x)) atTop (𝓝 V) := by
    rcases a.eq_or_lt with rfl|h
    · simp only [mul_zero]
      exact ⟨_,tendsto_const_nhds⟩
    exact ⟨_,(average_full l i).comp (tendsto_id.atTop_mul_const h)⟩
  obtain ⟨A,u⟩ := aux 0 x₁ p
  obtain ⟨B,v⟩ := aux 2 x₂ q
  have w := (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (u.add v)
  rw [zero_smul] at w
  exact w

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

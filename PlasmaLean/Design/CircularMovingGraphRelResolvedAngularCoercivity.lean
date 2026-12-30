/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTriangle

/-! # Coercivity of the response on the full unbounded quadrant from closed-triangle compactness -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)



theorem in_triangle (p : 0 ≤ s) (q : 0 ≤ t) :
    (s/(1+s+t),t/(1+s+t)) ∈ triangle := by
  have i : 0 < 1+s+t := by positivity
  refine ⟨⟨⟨div_nonneg p i.le,(div_le_one i).mpr (by linarith)⟩,
    ⟨div_nonneg q i.le,(div_le_one i).mpr (by linarith)⟩⟩,?_⟩
  change s/(1+s+t)+t/(1+s+t) ≤ 1
  rw [← add_div,div_le_one i]
  linarith

theorem normalization (p : 0 ≤ s) (q : 0 ≤ t) :
    (1+s+t) • simplexSlope d (s/(1+s+t)) (t/(1+s+t)) = affine d s t := by
  have i : 0 < 1+s+t := by positivity
  rw [simplexSlope,affine,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
    mul_div_cancel₀ _ i.ne',mul_div_cancel₀ _ i.ne',
    show (1+s+t)*(1-s/(1+s+t)-t/(1+s+t)) = 1 by field_simp; ring,one_smul]

theorem triangle_bound {F : ℝ × ℝ → ℝ} (g : Continuous F)
    (m : ∀ z ∈ triangle, 0 < F z) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ z ∈ triangle, F z ∈ Icc a b := by
  have j : triangle.Nonempty := ⟨_,in_triangle (s:=0) le_rfl (t:=0) le_rfl⟩
  obtain ⟨a,i,h⟩ := compact_triangle.exists_isMinOn j g.continuousOn
  obtain ⟨b,k,v⟩ := compact_triangle.exists_isMaxOn j g.continuousOn
  exact ⟨F a,m a i,F b,m b k,fun _ z => ⟨h z,v z⟩⟩

theorem linear_growth (u : ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), affine d s t ≠ 0) :
    ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      ‖affine d s t‖ ∈ Icc (m*(1+s+t)) (M*(1+s+t)) := by
  obtain ⟨a,i,b,k,h⟩ := triangle_bound (simplexSlope_cont d).norm
    (fun z l => norm_pos_iff.mpr (simplexSlope_ne d u z l))
  refine ⟨a,i,b,k,?_⟩
  intro s p t q
  have n : 0 ≤ 1+s+t := by positivity
  rw [← normalization d p q,norm_smul,Real.norm_of_nonneg n,mul_comm (1+s+t)]
  obtain ⟨h₁,h₂⟩ := h _ (in_triangle p q)
  exact ⟨mul_le_mul_of_nonneg_right h₁ n,mul_le_mul_of_nonneg_right h₂ n⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

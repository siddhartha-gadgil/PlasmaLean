/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMoments

/-! # Passing the energy cutoffs to the continuous packet densities -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

/-- An almost-everywhere kinetic energy cap implies the corresponding
pointwise momentum radius wherever the packet density is nonzero. -/
theorem packet_radius (s : Matched.Seed) {B : ℝ} (p : 0 ≤ Rₘ)
    (k : ∀ᵐ u ∂s.law, shellK s.mass u ≤ B)
    (h : B*(2*s.mass+B) ≤ Rₘ^2) (u : Space) (n : s.packet.f u ≠ 0) :
    ‖u‖ ≤ Rₘ := by
  let f (x : Space) := max (‖x‖ - Rₘ) 0
  have r : Continuous f := by unfold f; fun_prop
  have d : f =ᵐ[s.law] (fun _ => 0) := by
    filter_upwards [k] with x hx
    unfold shellK at hx
    have i : Real.sqrt (s.mass^2+‖x‖^2) ≤ s.mass+B := by linarith
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) i 2
    rw [Real.sq_sqrt (by positivity)] at e
    apply max_eq_right
    have w : ‖x‖ ≤ Rₘ := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) p
      linarith only [e,h]
    exact sub_nonpos.mpr w
  by_contra! v
  have a := s.packet.c.mul r
  have l : 0 < ∫ x, s.packet.f x * f x := integral_pos_of_integrable_nonneg_ne_zero a
    (a.integrable_of_hasCompactSupport s.packet.k.mul_right)
    (fun x => mul_nonneg (s.packet.p x) (le_max_right _ _))
    (x:=u) (mul_ne_zero n (lt_max_of_lt_left (sub_pos.mpr v)).ne')
  rw [s.packet.eval f r.measurable,integral_congr_ae d,integral_zero] at l
  exact (lt_irrefl _ l)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

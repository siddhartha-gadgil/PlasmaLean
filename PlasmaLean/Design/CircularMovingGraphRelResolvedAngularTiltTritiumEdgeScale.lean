/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeCap

/-! # A positive physical current projection on an arbitrarily cold cap -/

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


namespace Tritium
open Velocity LaunchStress
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

theorem Radial.expanded (a : Radial v p n) (d : BalancedPulse b W S w Λ L F hi rate)
    (h : 0 < ⟪E,u.weight p⟫) :
    ∃ D : ℝ, (∃ x, D < ⟪x,n⟫ ∧ 0 < gasFraction v w Λ x) ∧
    ∀ x, D < ⟪x,n⟫ → 0 < gasFraction v w Λ x →
      0 < ⟪E,(J.state w Λ (S (w/Λ))).current x⟫ := by
  obtain ⟨D,⟨x,l,f⟩,k⟩ := a.cap u h (div_pos d.width d.length)
  have t (z : Space) : gasFraction v w Λ z =
      fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • z) := by
    have m := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet z
    rw [mul_div_cancel₀ _ d.length.ne'] at m
    exact m
  refine ⟨Λ*D,⟨Λ • x,?_,?_⟩,?_⟩
  · rw [real_inner_smul_left]
    exact mul_lt_mul_of_pos_left l d.length
  · rw [t,inv_smul_smul₀ d.length.ne']
    exact f
  intro z e m
  rw [t] at m
  have b : D < ⟪Λ⁻¹ • z,n⟫ := by
    rw [real_inner_smul_left,inv_mul_eq_div,lt_div_iff₀ d.length,mul_comm]
    exact e
  have j := current_expand d.length (w/Λ) (sheets v) u.measurable z
  rw [mul_div_cancel₀ _ d.length.ne'] at j
  change 0 < ⟪E,sheetCurrent w (Mollifier.surface Λ (sheets v))
    (fun y => u.weight (Λ⁻¹ • y)) z⟫
  rw [j,real_inner_smul_right]
  exact mul_pos (inv_pos.mpr d.length) (k _ b m)

theorem Radial.cold (a : Radial v p n) (d : BalancedPulse b W S w Λ L F hi rate)
    (h : 0 < ⟪E,u.weight p⟫) (e : 0 < η) :
    ∃ D : ℝ, (∃ x, D < ⟪x,n⟫ ∧ 0 < gasFraction v w Λ x) ∧
    ∀ x, D < ⟪x,n⟫ → 0 < gasFraction v w Λ x →
      gasFraction v w Λ x < η ∧ 0 < ⟪E,(J.state w Λ (S (w/Λ))).current x⟫ := by
  obtain ⟨D,i,k⟩ := a.expanded d h
  obtain ⟨o,g,w'⟩ := plane_region v d.length
  obtain ⟨L,j,q⟩ := support_plane w d.width _ o g w' η e n a.unit
  refine ⟨max D L,?_,?_⟩
  · rcases le_total D L with u|u
    · rw [max_eq_right u]
      exact j
    rw [max_eq_left u]
    exact i
  intro z r s
  exact ⟨(q z ((le_max_right _ _).trans r.le)).1,k z ((le_max_left _ _).trans_lt r) s⟩

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

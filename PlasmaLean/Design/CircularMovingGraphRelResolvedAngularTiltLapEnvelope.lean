/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapRoof

/-! # An integrated envelope independent of the lower radius and the collision strength -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

namespace Lap

variable {L α ρ ξ S : ℝ}

theorem roof_continuous (L : ℝ) (a : 0 ≤ α) (p : 0 < ρ) : Continuous (roof L α ρ) := by
  unfold roof
  exact continuous_const.div (by fun_prop) (fun ξ => by positivity)

def primitive (L α ρ ξ : ℝ) :=
  -(2 * scale L) / (1 + Real.sqrt (α*ξ + ρ^3))

theorem primitive_derivative (L : ℝ) (a : 0 ≤ α) (p : 0 < ρ) (h : 0 ≤ ξ) :
    HasDerivAt (primitive L α ρ) (roof L α ρ ξ) ξ := by
  have w := ((hasDerivAt_id' ξ).const_mul α).add_const (ρ^3)
  have d := (w.sqrt (by dsimp; positivity)).const_add 1
  have k := (hasDerivAt_const ξ (-(2 * scale L))).div d (by dsimp; positivity)
  unfold roof
  rw [max_eq_left h]
  convert k using 1
  · rfl
  · dsimp only
    field_simp
    ring

theorem roof_integral (pL : 0 < L) (a : 0 ≤ α) (p : 0 < ρ) (h : 0 ≤ S) :
    (∫ ξ in (0:ℝ)..S, roof L α ρ ξ) ≤ 2*scale L := by
  have t : ∀ ξ ∈ uIcc (0:ℝ) S, HasDerivAt (primitive L α ρ) (roof L α ρ ξ) ξ := by
    rw [uIcc_of_le h]
    exact fun _ j => primitive_derivative L a p j.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt t
    ((roof_continuous L a p).intervalIntegrable _ _)]
  have z : 0 ≤ 2*scale L := by unfold scale; positivity
  have g : primitive L α ρ S ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr z) (by positivity)
  have e : -primitive L α ρ 0 ≤ 2 * scale L := by
    rw [primitive,← neg_div,neg_neg]
    exact div_le_self z (le_add_of_nonneg_right (by positivity))
  linarith only [g,e]

end Lap

open Lap

theorem envelope (L : ℝ) (pL : 0 < L) :
    ∃ C ≥ (0:ℝ), ∀ α ≥ (0:ℝ), ∀ ρ > (0:ℝ), ∃ H : ℝ → ℝ, Continuous H ∧
      (∀ ξ ≥ (0:ℝ), 0 ≤ H ξ) ∧
      (∀ S ≥ (0:ℝ), (∫ ξ in (0:ℝ)..S, H ξ) ≤ C) ∧
      ∀ x ∈ Icc ρ L, ∀ ξ ≥ (0:ℝ), let ν := α/x^3
        x^2 * ν * (1+ν*ξ) * Real.exp (-(ν*ξ)) ≤ H ξ := by
  refine ⟨2*scale L,by unfold scale; positivity,?_⟩
  intro α a ρ p
  refine ⟨roof L α ρ,roof_continuous L a p,?_,fun _ h => roof_integral pL a p h,?_⟩
  · intro ξ _
    unfold roof scale
    positivity
  exact fun _ u _ q => majorize p a u.1 u.2 q

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

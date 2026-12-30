/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRegion

/-! # One fixed envelope on the core and a second at high momentum -/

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

variable {m : ℝ} {α : Fin 6 → ℝ} {ℓ : Space → Space} {a : Space → Space → ℝ}
  {χ : ℝ → ℝ} {f : Response} {r R M N ε C ρ D ξ A L S P X Y : ℝ} {i : Fin 6}

theorem Scaled.two_regions (s : Scaled m (α i) ℓ a χ f r R M N ε C)
    (cut : Cut χ ρ D) (ha : 0 ≤ α i) (pa : 1 ≤ A)
    (pc : 0 ≤ C) (cp : C ≤ P) (pm : 0 ≤ M) (pn : 0 ≤ N)
    {H G : ℝ → ℝ} (lo : Ceiling A S (P*M) ρ X α H)
    (hi : Ceiling (max L A) S (P*(M+N)) ρ Y α G)
    (x : 0 ≤ ξ) (w : Ray) (p : Space) (np : p ≠ 0) (l : ‖p‖ ≤ L)
    (v : ‖V m p‖ ≤ R) (v₀ : ‖p‖ ≤ A → ‖V m p‖ ≤ r)
    {J : Space → ℝ} (j : ‖p‖ ≤ A → 2 + 1 / ‖p‖^2 ≤ J p) :
    let b := scaled m (α i) ℓ χ f
    let d := if ‖p‖ ≤ A then J p * H ξ else G ξ
    |b ξ w p| ≤ d ∧ ‖fderiv ℝ (fun y => b ξ y p) (w:Space)‖ ≤ d ∧
      ‖fderiv ℝ (b ξ w) p‖ ≤ d ∧ 2 ≤ d := by
  have pp := norm_pos_iff.mpr np
  have h := lo.floor ξ x
  have g := hi.floor ξ x
  intro b d
  by_cases z : ‖p‖ ≤ A
  · have m : C * (if ‖V m p‖ ≤ r then M else N) ≤ P*M := by
      rw [ite_eq_left (v₀ z)]
      exact mul_le_mul_of_nonneg_right cp pm
    have k : 1 ≤ J p := by linarith [j z,show 0 ≤ 1/‖p‖^2 by positivity]
    have n : 2 ≤ J p * H ξ :=
      h.trans (le_mul_of_one_le_left (by linarith) k)
    have q : 1 ≤ ‖p‖^2 * J p := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < ‖p‖^2)).mp (by linarith [j z])

    have e : H ξ ≤ ‖p‖^2 * (J p * H ξ) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by linarith) q
    obtain ⟨b₁,b₂,b₃⟩ := s.region cut ha lo x w p np z v m (by linarith : 0 ≤ J p * H ξ) e
    rw [show d = J p * H ξ from ite_eq_left z]
    exact ⟨b₁,b₂,b₃,n⟩
  have m : C * (if ‖V m p‖ ≤ r then M else N) ≤ P*(M+N) := by
    split
    · exact mul_le_mul cp (le_add_of_nonneg_right pn) pm (pc.trans cp)
    exact mul_le_mul cp (le_add_of_nonneg_left pm) pn (pc.trans cp)
  have q : 1 ≤ ‖p‖^2 := by nlinarith [lt_of_not_ge z]
  have e : G ξ ≤ ‖p‖^2 * G ξ := le_mul_of_one_le_left (by linarith) q
  obtain ⟨b₁,b₂,b₃⟩ := s.region cut ha hi x w p np (le_max_of_le_left l) v m
    (by linarith : 0 ≤ G ξ) e
  rw [show d = G ξ from ite_eq_right z]
  exact ⟨b₁,b₂,b₃,g⟩

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

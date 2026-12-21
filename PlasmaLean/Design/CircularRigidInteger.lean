/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidComparison
public import PlasmaLean.Design.CircularRigidPhase

/-! # Eliminating the integer ambiguity in an angular lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

theorem lift_agrees {X L : ℝ → ℝ} {Ω : ℝ} (cx : Continuous X) (cl : Continuous L)
    (per : ∀ t, X (t+2*π) = X t+2*π)
    (congr : ∀ t, ∃ k : ℤ, L t = X (t+Ω) + k • (2*π))
    (near : ∀ t, |L t - X t - Ω| < 2*π) : ∀ t, L t = X (t+Ω) := by
  let D := fun t => |L t - X (t+Ω)|
  have cd : Continuous D := (cl.sub (cx.comp (continuous_id.add continuous_const))).abs
  have gap (t) (h : L t ≠ X (t+Ω)) : 2*π ≤ D t := by
    obtain ⟨k,hk⟩ := congr t
    have nz : k ≠ 0 := by intro e; simp [e,h] at hk
    have one : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs nz
    unfold D
    rw [hk,add_sub_cancel_left,zsmul_eq_mul,abs_mul,abs_of_pos two_pi_pos]
    exact le_mul_of_one_le_left two_pi_pos.le one
  obtain ⟨a,b,ha,hb⟩ := phase_coincides cx continuous_id strictMono_id per (fun _ => rfl) Ω
  change X a = b at ha
  change X (a+Ω) = b+Ω at hb
  have low : D a < 2*π := by
    unfold D
    rw [hb,← ha,← sub_sub]
    exact near a
  have zero : D a = 0 := by
    have e : L a = X (a+Ω) := by_contra fun h => low.not_ge (gap a h)
    simp [D,e]
  intro t
  by_contra ne
  obtain ⟨u,hu⟩ := intermediate_value_univ a t cd
    (show π ∈ Icc (D a) (D t) from ⟨zero.trans_le pi_pos.le,by linarith [gap t ne,pi_pos]⟩)
  have neq : L u ≠ X (u+Ω) := by
    intro e
    simp [D,e,pi_pos.ne] at hu
  linarith [gap u neq,pi_pos]

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmallTwist
public import PlasmaLean.Theory.Circular.SmallTwistFrequency
public import PlasmaLean.Theory.Circular.SmallDivisor

/-! # Frequency selection in the interior of the magnetic twist interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

def GoodFrequency (τ s r : ℝ) : Prop :=
  r ∈ Icc (2:ℝ) 4 ∧ ∀ q : ℕ, 0 < q →
    s^2 * (|τ|/(4*π)) ≤ (q:ℝ) *
      ‖Complex.exp ((((q:ℝ)*(omega*(2*π)+s^2*(τ*r))) : ℝ) * Complex.I) - 1‖

private theorem select_action {L : ℝ} (hl : L ≠ 0) (short : 2*|L| ≤ 1) :
    ∃ r ∈ Icc (2:ℝ) 4, ∀ q : ℕ, 0 < q → ∀ k : ℤ,
      (2*|L|)/16 ≤ (q:ℝ)*|q*(omega + L*r)-k| := by
  let a := omega + 3*L - |L|
  let b := omega + 3*L + |L|
  have len : b-a = 2*|L| := by unfold a b; ring
  have lt : a < b := sub_pos.mp (by rw [len]; positivity)
  obtain ⟨x,hx,h⟩ := select_frequency lt (len ▸ short)
  let r := (x-omega)/L
  have eq : omega + L*r = x := by unfold r; field_simp; ring
  refine ⟨r,?_,by rw [eq,← len]; exact h⟩
  rw [← eq] at hx
  obtain ⟨lb,ub⟩ := hx
  unfold a at lb
  unfold b at ub
  rcases lt_or_gt_of_ne hl with hn|hp
  · rw [abs_of_neg hn] at lb ub
    exact ⟨le_of_mul_le_mul_left (a := -L) (by linarith) (by linarith),
      le_of_mul_le_mul_left (a := -L) (by linarith) (by linarith)⟩
  · rw [abs_of_pos hp] at lb ub
    exact ⟨le_of_mul_le_mul_left (by linarith) hp,le_of_mul_le_mul_left (by linarith) hp⟩

theorem good_frequency {τ : ℝ} (ht : τ ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ r, GoodFrequency τ s r := by
  let f := fun s : ℝ => s^2*τ/(2*π)
  have cf : Continuous (fun s => 2*|f s|) := by unfold f; fun_prop
  have short : ∀ᶠ s in 𝓝 (0:ℝ), 2*|f s| < 1 :=
    cf.continuousAt.eventually (gt_mem_nhds (by simp [f]))
  filter_upwards [short.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hn
  change s ≠ 0 at hn
  have ne : f s ≠ 0 := by unfold f; positivity
  obtain ⟨r,hr,h⟩ := select_action ne hs.le
  refine ⟨r,hr,?_⟩
  intro q hq
  have d := frequency_divisor (by positivity : 0 < (2*|f s|)/16) h q hq
  have eq : 2*π*(q*(omega+f s*r)) = q*(omega*(2*π)+s^2*(τ*r)) := by
    unfold f; field_simp
  rw [eq] at d
  have c : 4 * (2*|f s|/16) = s^2*(|τ|/(4*π)) := by
    unfold f
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg s),abs_of_pos (by positivity : 0 < 2*π)]
    ring
  rwa [c] at d

end PlasmaLean.Circular.Construction.Flow

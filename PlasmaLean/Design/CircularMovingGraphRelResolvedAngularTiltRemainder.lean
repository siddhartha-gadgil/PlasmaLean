/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCenter

/-! # Pointwise control up to the poles by weighted Taylor remainders -/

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

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

def remainder (y : ℕ → ℝ → ℝ → ℝ) (r : ℝ) (j k q n : ℕ) (t x : ℝ) :=
  ∫ z in (0:ℝ)..x, (x-z)^q * rescaled y r j (k+q+1) n t z

theorem Chain.remainder_step (c : Chain y) (r : ℝ) (j k q n : ℕ) (t x : ℝ) :
    ((q:ℝ)+1) * remainder y r j k q n t x =
      remainder y r j k (q+1) n t x + x^(q+1) * rescaled y r j (k+q+1) n t 0 := by
  let u := fun z : ℝ => (x-z)^(q+1)
  let u' := fun z : ℝ => -((q:ℝ)+1) * (x-z)^q
  have d (z : ℝ) : HasDerivAt u (u' z) z := by
    convert (((hasDerivAt_id' z).const_sub x).pow (q+1)) using 1
    simp only [u',Nat.succ_sub_one]
    push_cast
    ring
  have v : Continuous u' := by unfold u'; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ => d z) (fun z _ => c.rescaled_z r j (k+q+1) n t z)
    (v.intervalIntegrable 0 x) ((c.rescaled_cont r j (k+q+1+1) n t).intervalIntegrable _ _)
  simp only [u,u',sub_self,zero_pow (Nat.succ_ne_zero q),zero_mul,sub_zero,mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold remainder
  rw [← Nat.add_assoc k q 1]
  linarith only [h]

theorem distance_pole {x z : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hz : z ∈ uIcc 0 x) :
    |x-z| ≤ 1-z^2 := by
  rcases le_total 0 x with l | l
  · rw [uIcc_of_le l] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    nlinarith [hz.1,hz.2,hx.2,mul_le_of_le_one_right hz.1 (hz.2.trans hx.2)]
  rw [uIcc_of_ge l] at hz
  rw [abs_of_nonpos (sub_nonpos.mpr hz.1)]
  nlinarith [hz.1,hz.2,hx.1,mul_nonpos_of_nonpos_of_nonneg hz.2
    (show 0 ≤ z+1 by linarith [hz.1,hx.1])]

theorem Chain.remainders (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k q d : ℕ)
    (hq : k+2 ≤ q+d) :
    ∃ C ≥ (0:ℝ), ∀ n t, 0 ≤ t → ∀ x ∈ Icc (-1:ℝ) 1,
      |remainder y r j k q n t x| ≤ C := by
  induction d generalizing q with
  | zero =>
    obtain ⟨C,u,h⟩ := c.controlled_integral p j (k+q+1) q (by omega) (D:=1) zero_le_one
    refine ⟨C,u,fun n t ht x hx => h n t ht _ (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
      x hx (fun z => (x-z)^q) (by fun_prop) ?_⟩
    intro z hz
    rw [one_mul,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (distance_pole hx hz) _
  | succ d ih =>
    obtain ⟨A,a,g⟩ := ih (q+1) (by omega)
    obtain ⟨B,b,h⟩ := c.center p j (k+q+1)
    refine ⟨A+B,by positivity,?_⟩
    intro n t ht x hx
    have v : 1 ≤ (q:ℝ)+1 := by simp
    apply (le_mul_of_one_le_left (abs_nonneg _) v).trans
    rw [← abs_of_nonneg (zero_le_one.trans v),← abs_mul,c.remainder_step]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_pow]
    exact add_le_add (g n t ht x hx)
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))).trans
        (h n t ht))

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

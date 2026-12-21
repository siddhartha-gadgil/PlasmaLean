/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Continuous arguments on the plane and their integer period shifts -/

public section
namespace PlasmaLean.Forms
open Set Filter Topology Real Complex

/-- A nowhere-zero continuous function on the plane has a continuous argument. -/
theorem exists_angle_lift {g : ℝ × ℝ → ℂ} (hg : Continuous g) (h0 : ∀ p, g p ≠ 0) :
    ∃ Θ : ℝ × ℝ → ℝ, Continuous Θ ∧ ∀ p, g p = (‖g p‖ : ℂ) * Complex.exp (Θ p * I) := by
  have hU : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ
    hg.continuousOn (by rintro ⟨p, -, hp⟩; exact h0 p hp)
  have hfc' : Continuous f := continuousOn_univ.mp hfc
  refine ⟨fun p => (f p).im, Complex.continuous_im.comp hfc', fun p => ?_⟩
  have hp : g p = Complex.exp (f p) := (hf (mem_univ p)).symm
  have hn : ‖g p‖ = Real.exp (f p).re := by rw [hp, Complex.norm_exp]
  rw [hn, hp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im (f p)).symm

/-- A continuous real function on the plane with integer values is constant. -/
theorem const_of_int_valued {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hZ : ∀ p, ∃ n : ℤ, F p = n)
    (p q : ℝ × ℝ) : F p = F q := by
  obtain ⟨m, hm⟩ := hZ p
  obtain ⟨n, hn⟩ := hZ q
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ q)
      hF.continuousOn (show (m : ℝ) + 1 / 2 ∈ Icc (F p) (F q) from by
        rw [hm, hn] at hlt ⊢
        have h' : m + 1 ≤ n := by exact_mod_cast hlt
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨k, hk⟩ := hZ r
    rw [hk] at hr
    have h1 : m < k := by exact_mod_cast (by linarith : (m : ℝ) < k)
    have h2 : k < m + 1 := by exact_mod_cast (by push_cast; linarith : (k : ℝ) < (m + 1 : ℤ))
    omega
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ p)
      hF.continuousOn (show (n : ℝ) + 1 / 2 ∈ Icc (F q) (F p) from by
        rw [hm, hn] at hlt ⊢
        have h' : n + 1 ≤ m := by exact_mod_cast hlt
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨k, hk⟩ := hZ r
    rw [hk] at hr
    have h1 : n < k := by exact_mod_cast (by linarith : (n : ℝ) < k)
    have h2 : k < n + 1 := by exact_mod_cast (by push_cast; linarith : (k : ℝ) < (n + 1 : ℤ))
    omega

/-- Equal nonzero values with the same norm have arguments differing by a multiple of `2π`. -/
theorem exists_int_of_polar_eq {z w : ℂ} {a b : ℝ} (hz : z ≠ 0)
    (ha : z = (‖z‖ : ℂ) * Complex.exp (a * I)) (hb : w = (‖w‖ : ℂ) * Complex.exp (b * I))
    (hzw : w = z) : ∃ n : ℤ, b = a + n * (2 * π) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have he : Complex.exp (b * I) = Complex.exp (a * I) := by
    rw [hzw] at hb
    exact mul_left_cancel₀ hn (hb.symm.trans ha)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im] using this

/-- **The argument changes by a fixed multiple of `2π` along a period of `g`.** -/
theorem exists_int_shift {g : ℝ × ℝ → ℂ} {Θ : ℝ × ℝ → ℝ} (hΘc : Continuous Θ)
    (h0 : ∀ p, g p ≠ 0) (hΘ : ∀ p, g p = (‖g p‖ : ℂ) * Complex.exp (Θ p * I)) (v : ℝ × ℝ)
    (hv : ∀ p, g (p + v) = g p) : ∃ k : ℤ, ∀ p, Θ (p + v) = Θ p + k * (2 * π) := by
  have hZ : ∀ p, ∃ n : ℤ, (Θ (p + v) - Θ p) / (2 * π) = n := fun p => by
    obtain ⟨n, hn⟩ := exists_int_of_polar_eq (h0 p) (hΘ p) (hΘ (p + v)) (hv p)
    exact ⟨n, by rw [hn]; field_simp; ring⟩
  have hF : Continuous fun p => (Θ (p + v) - Θ p) / (2 * π) :=
    ((hΘc.comp (continuous_id.add continuous_const)).sub hΘc).div_const _
  obtain ⟨k, hk⟩ := hZ 0
  refine ⟨k, fun p => ?_⟩
  have := (const_of_int_valued hF hZ p 0).trans hk
  field_simp at this
  linarith

end PlasmaLean.Forms

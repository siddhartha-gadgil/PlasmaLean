/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeApproximation
public import Mathlib.Analysis.Complex.Hadamard

/-! # Interpolation of a twelfth-order real error on a thin complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real Set Complex.HadamardThreeLines PlasmaLean.Circular.CoilControl.Newton

theorem strip_interpolate {f : ℂ → Angles} {σ C : ℝ} (p : 0 < σ) (pc : 0 < C)
    (hol : ∀ z : ℂ, |z.im| < 32*σ → DifferentiableAt ℂ f z)
    (bd : ∀ z : ℂ, |z.im| < 32*σ → ‖f z‖ ≤ C)
    (real : ∀ t : ℝ, ‖f t‖ ≤ C*σ^12) (z : ℂ) (hz : |z.im| < 7*σ) : ‖f z‖ ≤ C*σ^9 := by
  let L : ℂ → ℂ := fun w => z.re + 4*Complex.I*z.im*w
  have im (w : ℂ) : (L w).im = 4*z.im*w.re := by simp [L,Complex.mul_re,Complex.mul_im]
  have sub (w : ℂ) (hw : w ∈ verticalClosedStrip 0 1) : |(L w).im| < 32*σ := by
    change w.re ∈ Icc (0:ℝ) 1 at hw
    rw [im,abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (mul_le_of_le_one_right (by positivity) hw.2).trans_lt (by linarith)
  have d : DifferentiableOn ℂ (f ∘ L) (verticalClosedStrip 0 1) :=
    fun w hw => ((hol _ (sub w hw)).comp w (f := L) (by unfold L; fun_prop)).differentiableWithinAt
  have incl : verticalStrip 0 1 ⊆ verticalClosedStrip 0 1 := fun _ h => Ioo_subset_Icc_self h
  have dc : DiffContOnCl ℂ (f ∘ L) (verticalStrip 0 1) :=
    ⟨d.mono incl,d.continuousOn.mono (closure_minimal incl
      (isClosed_Icc.preimage Complex.continuous_re))⟩
  have b : BddAbove ((norm ∘ (f ∘ L)) '' verticalClosedStrip 0 1) := by
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact bd _ (sub w hw)
  let t : ℂ := ((1/4:ℝ):ℂ)
  have mem : t ∈ verticalClosedStrip 0 1 := by norm_num [verticalClosedStrip,t]
  have eq : L t = z := by
    apply Complex.ext <;> norm_num [L,t,Complex.mul_re,Complex.mul_im]
    ring
  have lo (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {(0:ℝ)}) : ‖(f ∘ L) w‖ ≤ C*σ^12 := by
    change w.re = 0 at hw
    have e : ((L w).re : ℂ) = L w := Complex.ext rfl (by simp [im,hw])
    simpa only [Function.comp_apply,e] using real (L w).re
  have hi (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {(1:ℝ)}) : ‖(f ∘ L) w‖ ≤ C :=
    bd _ (sub w (show w.re ∈ Icc (0:ℝ) 1 from (show w.re = 1 from hw).symm ▸
      right_mem_Icc.mpr zero_le_one))
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ mem dc b lo hi
  rw [Function.comp_apply,eq,show t.re = 1/4 from rfl,Real.mul_rpow pc.le (by positivity),
    mul_right_comm,← Real.rpow_add pc,sub_add_cancel,Real.rpow_one,← Real.rpow_natCast_mul p.le,
    show (12:ℕ) * (1 - 1/4:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.RotationSeries

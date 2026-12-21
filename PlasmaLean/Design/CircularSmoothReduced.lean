/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCenteredBound
public import PlasmaLean.Design.CircularMeanBounds
public import PlasmaLean.Design.CircularSmoothFourier
public import PlasmaLean.Design.CircularCenteredRegular
public import PlasmaLean.Design.CircularFrameSolve

/-! # Solving the normal and angular correction with finite regularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r μ : ℝ}

private theorem scaled_mean {f : ℝ → ℝ} {m d M : ℝ}
    (fd : FourierData τ f m) (h : ∀ t, |d*f t| ≤ M) : |d*m| ≤ M := by
  by_cases hd : d = 0
  · simpa [hd] using h 0
  have b (t : ℝ) : |f t| ≤ M / |d| := by
    rw [le_div_iff₀ (abs_pos.mpr hd),mul_comm,← abs_mul]; exact h t
  have m' : |m| ≤ M / |d| := abs_le.mpr
    (fd.mean_bound (fun t => (abs_le.mp (b t)).1) (fun t => (abs_le.mp (b t)).2))
  rw [abs_mul,mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr hd)).mp m'

/-- Pointwise conditions on the gauge and shear suffice to control the
mean system. Its determinant does not require a uniform bound on the
unscaled solution of the multiplier equation. -/
theorem solve_smooth_reduced (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {B P D C : ℝ → ℝ} (hμ : 1/4 ≤ μ)
    (cb : ContDiff ℝ 6 B) (cp : ContDiff ℝ 6 P) (cd : ContDiff ℝ 3 D) (cc : ContDiff ℝ 3 C)
    (pb : Function.Periodic B (2*π)) (pp : Function.Periodic P (2*π))
    (pd : Function.Periodic D (2*π)) (pc : Function.Periodic C (2*π))
    (hp : ∀ t, |P t-1| ≤ 1/16) (hc : ∀ t, |C t-τ| ≤ |τ|/4) :
    ∃ (ξ η : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous η ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic η (2*π) ∧
      ReducedStep s (shift τ s r) μ B P D C ξ η b := by
  obtain ⟨B₀,fb⟩ := smooth_fourier τ (cb.of_le (by norm_num)) pb
  obtain ⟨P₀,fp⟩ := smooth_fourier τ (cp.of_le (by norm_num)) pp
  obtain ⟨C₀,fc⟩ := smooth_fourier τ cc pc
  have bp : 1-1/16 ≤ P₀ ∧ P₀ ≤ 1+1/16 :=
    fp.mean_bound (fun t => by linarith [(abs_le.mp (hp t)).1])
      (fun t => by linarith [(abs_le.mp (hp t)).2])
  have bc : τ-|τ|/4 ≤ C₀ ∧ C₀ ≤ τ+|τ|/4 :=
    fc.mean_bound (fun t => by linarith [(abs_le.mp (hc t)).1])
      (fun t => by linarith [(abs_le.mp (hc t)).2])
  apply solve_reduced hf ht hs hμ fb fp fc (by linarith) (by rw [abs_le]; constructor <;> linarith)
  intro w z hw hz
  have cw := hw.regular hf ht hs hμ cb
  have cz := hz.regular hf ht hs hμ cp
  obtain ⟨D₀,fd⟩ := smooth_fourier τ (cd.add (cc.mul cw)) (pd.add (pc.mul hw.2.1))
  obtain ⟨Z₀,fz⟩ := smooth_fourier τ (cc.mul cz) (pc.mul hz.2.1)
  refine ⟨D₀,Z₀,fd,fz,scaled_mean fz ?_⟩
  intro t
  have diff (x) : |P x-P₀| ≤ 1/8 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (hp x)
    rw [abs_le]; constructor <;> linarith
  have b := hz.scaled_bound hs (by linarith) diff t
  have e : |C t| ≤ 2*|τ| := by
    linarith [abs_sub_abs_le_abs_sub (C t) τ,hc t,abs_nonneg τ]
  change |(1-μ)/s^2*(C t*z t)| ≤ _
  rw [mul_left_comm,abs_mul]
  exact (mul_le_mul e b (abs_nonneg _) (by positivity)).trans_eq (by ring)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
